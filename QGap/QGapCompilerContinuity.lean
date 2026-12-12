import QGapCompilerStack

/-! Q19. Telescoping over the actual tensor products, followed by
the two entropy terms on the same reference-input state. The bound
is uniform over every finite reference and every block length. -/
noncomputable section
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section Telescope
variable {R N A B : Type*} [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
    {J K : Choi A B} {M : Square (R × (N → A))}

def hybrid (J K : Choi A B) (s : Finset N) (i : N) := if i ∈ s then K else J

omit [Nonempty B] [Fintype N] [Fintype A] [DecidableEq B] in
lemma hybrid_channel (hj : Channel J) (hk : Channel K) (s : Finset N) (i : N) :
    Channel (hybrid J K s i) := by
  unfold hybrid
  split
  · exact hk
  · exact hj

theorem telescope (hj : Channel J) (hk : Channel K) (hm : Density M)
    {v : ℝ} (hv : 0 < v) (hc : distance hj hk ≤ 2*v) (s : Finset N) :
    |vn (act (stack (hybrid J K s)) M) - vn (act (stack (fun _ => J)) M)| ≤
      s.card * localLoss (Fintype.card B) v := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show hybrid J K (∅:Finset N) = fun _ => J by funext i; simp [hybrid]]
    simp
  | @insert i s hi ih =>
    have he : (fun j : Rest i => hybrid J K (insert i s) j) =
        (fun j : Rest i => hybrid J K s j) := by
      funext j
      simp [hybrid, j.property]
    have hl : |vn (act (stack (hybrid J K (insert i s))) M) -
        vn (act (stack (hybrid J K s)) M)| ≤ localLoss (Fintype.card B) v := by
      rw [stack_vn i (hybrid_channel hj hk (insert i s)) hm, stack_vn i (hybrid_channel hj hk s) hm,
        he, show hybrid J K (insert i s) i = K by simp [hybrid],
        show hybrid J K s i = J by simp [hybrid,hi]]
      exact one_replacement hj hk (pending_density i (fun j => hybrid_channel hj hk s j) hm)
        hv hc
    refine (abs_sub_le _ _ _).trans ((add_le_add hl ih).trans_eq ?_)
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    ring

theorem all_replacements (hj : Channel J) (hk : Channel K) (hm : Density M)
    {v : ℝ} (hv : 0 < v) (hc : distance hj hk ≤ 2*v) :
    |vn (act (stack (fun _ => K)) M) - vn (act (stack (fun _ => J)) M)| ≤
      Fintype.card N * localLoss (Fintype.card B) v := by
  have h := telescope hj hk hm hv hc univ
  rw [show hybrid J K (univ : Finset N) = fun _ => K by funext i; simp [hybrid], card_univ] at h
  exact h

end Telescope

section Outputs
variable {R A B : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]

def discard (M : Square (R × A)) : Square (Unit × A) :=
  Matrix.of fun i j => ∑ r, M (r,i.2) (r,j.2)

omit [DecidableEq R] [DecidableEq A] in
lemma Density.discarded {M : Square (R × A)} (hm : Density M) : Density (discard M) := by
  have h : discard M = ∑ r : R, M.submatrix (fun i => (r,i.2)) (fun i => (r,i.2)) := by
    ext i j
    simp only [discard, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply]
  refine ⟨h.symm ▸ posSemidef_sum _ (fun r _ => hm.positive.submatrix _),?_⟩
  rw [← hm.total]
  simp only [Matrix.trace, Matrix.diag_apply, discard, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_unique]
  exact sum_comm

omit [DecidableEq R] [DecidableEq A] [Fintype B] [DecidableEq B] in
lemma discard_act (C : Choi A B) (M : Square (R × A)) :
    discard (act C M) = act C (discard M) := by
  ext i j
  simp only [discard, act, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Outputs

section Rates
variable {R N A B : Type*} [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
    {J K : Choi A B} {M : Square (R × (N → A))}

/-- The purification formula on pure M. The same entropy difference
is also bounded for all mixed reference-input states. -/
def referenceInfo (J : Choi A B) (M : Square (R × (N → A))) :=
  let W := act (stack (fun _ => J)) M
  bits (vn (discard W) - vn W)

def continuityCost (d v : ℝ) :=
  2 * (2*v * bits (Real.log d) + (1+v)*QGapSignals.bitH (v/(1+v)))

/-- Both terms are evaluated at exactly the same joint state. -/
theorem reference_continuity (hj : Channel J) (hk : Channel K) (hm : Density M)
    {v : ℝ} (hv : 0 < v) (hc : distance hj hk ≤ 2*v) :
    |referenceInfo K M - referenceInfo J M| ≤
      Fintype.card N * continuityCost (Fintype.card B) v := by
  have ha := all_replacements hj hk hm.discarded hv hc
  have hb := all_replacements hj hk hm hv hc
  unfold referenceInfo
  dsimp only
  rw [discard_act, discard_act]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold bits
  rw [← sub_div, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  have he : (Fintype.card N : ℝ) * continuityCost (Fintype.card B) v * Real.log 2 =
      2 * (Fintype.card N : ℝ) * localLoss (Fintype.card B) v := by
    unfold continuityCost bits QGapSignals.bitH localLoss
    field_simp
  rw [he]
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [ha1,hb2],by linarith only [ha2,hb1]⟩

#print axioms all_replacements
#print axioms reference_continuity
end Rates
end QGapCompiler
