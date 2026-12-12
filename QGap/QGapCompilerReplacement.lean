import QGapCompilerConditional

/-! Applying a channel directly to a density matrix with a spectator.
The trace norm used here is that of the *unnormalized* Choi difference. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder Kronecker
namespace QGapCompiler

section Channels
variable {R A B : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]

abbrev Choi (A B : Type*) := Matrix (A × B) (A × B) ℂ
abbrev Square (R : Type*) := Matrix R R ℂ

structure Channel (J : Choi A B) : Prop where
  positive : J.PosSemidef
  tp : ∀ x y, ∑ b, J (x,b) (y,b) = if x = y then 1 else 0

structure Density (M : Square R) : Prop where
  positive : M.PosSemidef
  total : M.trace = 1

def act (J : Choi A B) (M : Square (R × A)) : Square (R × B) :=
  Matrix.of fun i j =>
    ∑ x, ∑ y, M (i.1,x) (j.1,y) * J (x,i.2) (y,j.2)

def layer (M : Square (R × A)) (t : R × A) : Matrix R A ℂ :=
  Matrix.of fun i x => M (i,x) t

omit [DecidableEq R] [DecidableEq A] in
lemma act_gram (J : Choi A B) (G : Square (R × A)) :
    act J (G * Gᴴ) = ∑ t, (layer G t ⊗ₖ (1 : Square B)) * J * (layer G t ⊗ₖ 1)ᴴ := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp only [act, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, layer, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, apply_ite star, star_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [sum_mul]
  conv_lhs => enter [2,x]; rw [sum_comm]; enter [2,t]; rw [sum_comm]
  conv_lhs => rw [sum_comm]; enter [2,t]; rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {J K : Choi A B} {M : Square (R × A)}

lemma act_pos (hj : J.PosSemidef) (hm : M.PosSemidef) : (act J M).PosSemidef := by
  obtain ⟨G,h⟩ := QGapFee.factor M hm
  rw [h, act_gram]
  exact posSemidef_sum _ fun t _ => hj.mul_mul_conjTranspose_same _

omit [Fintype R] [DecidableEq R] [DecidableEq B] in
lemma act_part (hj : Channel J) (M : Square (R × A)) : part (act J M) = part M := by
  ext i j
  simp only [act, part, Matrix.of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, hj.tp, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

lemma Channel.output (hj : Channel J) (hm : Density M) : Density (act J M) := by
  refine ⟨act_pos hj.positive hm.positive,?_⟩
  rw [← part_trace, act_part hj, part_trace, hm.total]

omit [Fintype R] [DecidableEq R] [DecidableEq A] [Fintype B] [DecidableEq B] in
lemma act_sub (J K : Choi A B) (M : Square (R × A)) :
    act (J-K) M = act J M - act K M := by
  ext i j
  simp only [act, Matrix.of_apply, Matrix.sub_apply, mul_sub, sum_sub_distrib]

omit [DecidableEq R] in
lemma compress_trace (V : Matrix R A ℂ) {P : Square A} (hp : P.PosSemidef) :
    (V * P * Vᴴ).trace.re ≤ hs V * P.trace.re := by
  obtain ⟨G,h⟩ := QGapFee.factor P hp
  have ht : hs Gᴴ = hs G := by
    rw [← hs_trace_re, conjTranspose_conjTranspose, trace_mul_comm, hs_trace_re]
  have e : V * P * Vᴴ = V * G * (V * G)ᴴ := by
    rw [h, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, hs_trace_re, h, hs_trace_re]
  simpa only [conjTranspose_conjTranspose, ht] using hs_mul_le V Gᴴ


lemma act_trace_le (hj : J.PosSemidef) (hm : Density M) :
    (act J M).trace.re ≤ J.trace.re := by
  obtain ⟨G,h⟩ := QGapFee.factor M hm.positive
  have hg : ∑ t, hs (layer G t) = 1 := by
    have he : ∑ t, hs (layer G t) = hs G := by
      unfold hs
      rw [sum_comm]
      simp only [Fintype.sum_prod_type, layer, Matrix.of_apply]
      refine sum_congr rfl fun _ _ => ?_
      conv_rhs => rw [sum_comm]; enter [2,t]; rw [sum_comm]
    rw [he, ← hs_trace_re, ← h, hm.total, Complex.one_re]
  rw [h, act_gram, trace_sum, Complex.re_sum]
  conv_rhs => rw [← one_mul J.trace.re, ← hg, sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [← part_trace, part_sandwich, ← part_trace J]
  exact compress_trace _ (part_pos hj)

omit [DecidableEq B] in
lemma channel_trace (hj : Channel J) : J.trace = Fintype.card A := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, hj.tp, ite_true,
    sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- The Hermitian trace norm of the unnormalized Choi difference. -/
def distance (hj : Channel J) (hk : Channel K) :=
  ∑ i, |(hj.positive.isHermitian.sub hk.positive.isHermitian).eigenvalues i|

lemma channel_split (hj : Channel J) (hk : Channel K) :
    ∃ P Q : Choi A B, P.PosSemidef ∧ Q.PosSemidef ∧
      J - K = P - Q ∧ P.trace.re = distance hj hk / 2 := by
  let h := hj.positive.isHermitian.sub hk.positive.isHermitian
  let V : Choi A B := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  obtain ⟨P,Q,hp,hq,he,ht⟩ := split_spectrum V hv h.eigenvalues
  have hs : J-K = P-Q := h.spectral_theorem.trans he
  refine ⟨P,Q,hp,hq,hs,?_⟩
  have he' := congrArg Matrix.trace hs
  rw [trace_sub,trace_sub,channel_trace hj,channel_trace hk,sub_self] at he'
  have he'' := congrArg Complex.re ht
  rw [Complex.ofReal_re, Complex.add_re, ← sub_eq_zero.mp he'.symm] at he''
  change P.trace.re = (∑ i, |h.eigenvalues i|) / 2
  linarith

/-- One channel replacement at any joint input changes entropy by an
amount independent of the dimension of the spectator R. -/
theorem one_replacement [Nonempty B] (hj : Channel J) (hk : Channel K) (hm : Density M)
    {v : ℝ} (hv : 0 < v) (hc : distance hj hk ≤ 2*v) :
    |vn (act K M) - vn (act J M)| ≤ localLoss (Fintype.card B) v := by
  obtain ⟨P,Q,hp,hq,he,ht⟩ := channel_split hj hk
  have h := congrArg (fun U => act U M) he
  rw [act_sub, act_sub] at h
  have hr : part (act J M) = part (act K M) := by rw [act_part hj, act_part hk]
  exact local_continuity (hj.output hm).positive (hk.output hm).positive
    (hj.output hm).total (hk.output hm).total (act_pos hp hm.positive)
    (act_pos hq hm.positive) h hr hv ((act_trace_le hp hm).trans (by linarith))

#print axioms one_replacement
end Channels
end QGapCompiler
