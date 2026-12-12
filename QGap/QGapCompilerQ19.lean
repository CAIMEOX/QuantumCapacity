import QGapCompilerContinuity

/-! Equation (Q19) for the supremum over arbitrary purifications and
the regularized numerical expression of (1). No attainment assumption
is needed. This module does not formalize the channel coding theorem. -/
noncomputable section
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section Range
variable {Z : Type*} [Fintype Z] [DecidableEq Z] {M : Square Z}

lemma Density.entropy_nn (h : Density M) : 0 ≤ vn M := by
  let p := h.positive.isHermitian.eigenvalues
  have hp : ∑ i, p i = 1 := (total_eigs _).trans (by rw [h.total, Complex.one_re])
  rw [vn_eq h.positive.isHermitian, QGapProjection.entropy, neg_nonneg]
  refine sum_nonpos fun i _ => ?_
  have hi : p i ≤ 1 :=
    (single_le_sum (f := p) (fun j _ => h.positive.eigenvalues_nonneg j) (mem_univ i)).trans_eq hp
  exact mul_nonpos_of_nonneg_of_nonpos (h.positive.eigenvalues_nonneg _)
    (Real.log_nonpos (h.positive.eigenvalues_nonneg _) hi)

lemma Density.entropy_dim [Nonempty Z] (h : Density M) :
    vn M ≤ Real.log (Fintype.card Z) := by
  let p := h.positive.isHermitian.eigenvalues
  let d := (Fintype.card Z : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hp : ∑ i, p i = 1 := (total_eigs _).trans (by rw [h.total, Complex.one_re])
  have point (i : Z) : p i - d⁻¹ ≤ p i * Real.log (p i) + p i * Real.log d := by
    rcases (h.positive.eigenvalues_nonneg i).eq_or_lt with h0|h0
    · change 0 = p i at h0
      rw [← h0]
      simp [d]
    change 0 < p i at h0
    have hx := QGapProjection.xlogx_lower (mul_pos h0 hd).le
    rw [Real.log_mul h0.ne' hd.ne'] at hx
    apply le_of_mul_le_mul_right _ hd
    rw [sub_mul, inv_mul_cancel₀ hd.ne']
    linarith only [hx]
  have ht := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hp, one_mul,
    sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd.ne'] at ht
  rw [vn_eq h.positive.isHermitian]
  change -(∑ i, p i * Real.log (p i)) ≤ Real.log d
  linarith only [ht]

def Pure (M : Square Z) := ∃ u : Z → ℂ, ∀ i j, M i j = u i * star (u j)

/-- All pure states, with no constraint on the input distribution. -/
abbrev Tests (Z : Type*) [Fintype Z] := {M : Square Z // Density M ∧ Pure M}

instance tests_nonempty [Nonempty Z] : Nonempty (Tests Z) := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  let f : Z → ℂ := fun i => if i = z then 1 else 0
  let V : Matrix Z Unit ℂ := Matrix.of fun i _ => f i
  have he (i j : Z) : (V * Vᴴ) i j = f i * star (f j) := by
    simp only [Matrix.mul_apply, V, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_unique]
  refine ⟨⟨V * Vᴴ,⟨posSemidef_self_mul_conjTranspose _,?_⟩,f,he⟩⟩
  simp [Matrix.trace,he,f,apply_ite star]

lemma sup_dist {I : Type*} [Nonempty I] (f g : I → ℝ)
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    {k : ℝ} (h : ∀ i, |f i - g i| ≤ k) : |(⨆ i, f i) - (⨆ i, g i)| ≤ k := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    apply ciSup_le
    intro i
    linarith only [(abs_sub_le_iff.mp (h i)).1, le_ciSup hg i]
  · rw [sub_le_iff_le_add]
    apply ciSup_le
    intro i
    linarith only [(abs_sub_le_iff.mp (h i)).2, le_ciSup hf i]

end Range

section Regularize
variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] {J K : Choi A B}

abbrev Inputs (n : ℕ) (A : Type*) [Fintype A] := Tests ((Fin n → A) × (Fin n → A))

def a (J : Choi A B) (n : ℕ) := ⨆ M : Inputs n A, referenceInfo J M.val

def regularized (J : Choi A B) := ⨆ n : ℕ, a J (n+1) / ((n:ℝ)+1)

omit [Nonempty A] in
lemma test_bound (hj : Channel J) {n : ℕ} (M : Inputs n A) :
    referenceInfo J M.val ≤ (n:ℝ) * bits (Real.log (Fintype.card B)) := by
  have h := (stack_channel (N := Fin n) (fun _ => hj)).output M.property.1
  have hu := h.discarded.entropy_dim
  rw [Fintype.card_prod,Fintype.card_unit,one_mul,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at hu
  refine (bits_mono ((sub_le_self _ h.entropy_nn).trans hu)).trans_eq ?_
  unfold bits
  ring

omit [Nonempty A] in
lemma test_bounded (hj : Channel J) (n : ℕ) :
    BddAbove (Set.range (fun M : Inputs n A => referenceInfo J M.val)) := by
  refine ⟨(n:ℝ) * bits (Real.log (Fintype.card B)),?_⟩
  rintro _ ⟨M,rfl⟩
  exact test_bound hj M

lemma reg_bounded (hj : Channel J) :
    BddAbove (Set.range (fun n : ℕ => a J (n+1) / ((n:ℝ)+1))) := by
  refine ⟨bits (Real.log (Fintype.card B)),?_⟩
  rintro _ ⟨n,rfl⟩
  rw [div_le_iff₀' (by positivity : 0 < (n:ℝ)+1)]
  simpa only [a,Nat.cast_add,Nat.cast_one] using ciSup_le (test_bound hj (n := n+1))

/-- Uniform in n, including optimization over all joint block inputs. -/
theorem q19 (hj : Channel J) (hk : Channel K)
    {v : ℝ} (hv : 0 < v) (hc : distance hj hk ≤ 2*v) (n : ℕ) (hn : 0 < n) :
    |a K n - a J n| / n ≤ continuityCost (Fintype.card B) v := by
  rw [div_le_iff₀' (by positivity : 0 < (n:ℝ))]
  apply sup_dist _ _ (test_bounded hk n) (test_bounded hj n)
  intro M
  simpa only [Fintype.card_fin] using reference_continuity hj hk M.property.1 hv hc

/-- Continuity of the regularized expression in the coding theorem. -/
theorem q19_regularized (hj : Channel J) (hk : Channel K)
    {v : ℝ} (hv : 0 < v) (hc : distance hj hk ≤ 2*v) :
    |regularized K - regularized J| ≤ continuityCost (Fintype.card B) v := by
  apply sup_dist _ _ (reg_bounded hk) (reg_bounded hj)
  intro n
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  simpa only [Nat.cast_add,Nat.cast_one] using q19 hj hk hv hc (n+1) (Nat.succ_pos n)

#print axioms q19
#print axioms q19_regularized
end Regularize
end QGapCompiler
