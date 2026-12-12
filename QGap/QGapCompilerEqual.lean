import QGapCompilerMixture

/-! A continuity bound for classical-quantum states with equal quantum
marginal. The error uses only the size of the classical alphabet. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace QGapCompiler

section Equal
variable {Z O : Type*} [Fintype Z] [DecidableEq Z] [Fintype O] [DecidableEq O]

def Family (A : O → Matrix Z Z ℂ) : Prop :=
  (∀ o, (A o).PosSemidef) ∧ (∑ o, A o).trace = 1

variable {A B P Q : O → Matrix Z Z ℂ}

omit [DecidableEq O] [DecidableEq Z] in
lemma Family.pad (ha : Family A) (hp : ∀ i, (P i).PosSemidef)
    {v t : ℝ} (hv : 0 < v) (h : t ≤ v) (ht : (∑ i, P i).trace = (t:ℂ)) :
    Family ((v:ℂ)⁻¹ • (P + ((v-t:ℝ):ℂ) • A)) := by
  constructor
  · intro i
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, ← Complex.ofReal_inv]
    exact psd_scale ((hp i).add (psd_scale (ha.1 i) (sub_nonneg.mpr h))) (by positivity)
  · simp only [Pi.smul_apply, Pi.add_apply, ← smul_sum, sum_add_distrib, trace_smul,
      trace_add, ht, ha.2, smul_eq_mul, mul_one, Complex.ofReal_sub]
    rw [add_sub_cancel, inv_mul_cancel₀ (by positivity)]

omit [DecidableEq O] in
lemma corrections (ha : Family A) (hs : ∑ o, A o = ∑ o, B o)
    (D : O → Matrix Z Z ℝ) (hd : ∀ o, (D o).IsHermitian)
    (he : ∀ o, asComplex (D o) = A o - B o)
    {v : ℝ} (hv : 0 < v) (hc : ∑ o, QGapHash.traceNorm (hd o) ≤ 2*v) :
    ∃ P Q : O → Matrix Z Z ℂ, Family P ∧ Family Q ∧
      ∑ o, P o = ∑ o, Q o ∧ A + (v:ℂ) • Q = B + (v:ℂ) • P := by
  choose U V hu hv' heq ht using fun o => split_real _ (hd o)
  have he' : A - B = U - V := funext fun o => (he o).symm.trans (heq o)
  have hsum : ∑ o, U o = ∑ o, V o := by
    have h := congrArg (fun F : O → Matrix Z Z ℂ => ∑ o, F o) he'
    simp only [Pi.sub_apply, sum_sub_distrib, hs, sub_self] at h
    exact sub_eq_zero.mp h.symm
  let t := (∑ o, QGapHash.traceNorm (hd o)) / 2
  have ht' : (∑ o, U o).trace = (t:ℂ) := by
    have h := sum_congr (s₁ := univ) rfl fun o _ => ht o
    rw [sum_add_distrib, ← trace_sum, ← trace_sum, ← hsum, ← Complex.ofReal_sum] at h
    unfold t
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination h/2
  have ht'' : t ≤ v := by unfold t; linarith
  refine ⟨_,_,ha.pad hu hv ht'' ht',ha.pad hv' hv ht'' (hsum ▸ ht'),?_,?_⟩
  · simp only [Pi.smul_apply, Pi.add_apply, ← smul_sum, sum_add_distrib, hsum]
  · rw [smul_inv_smul₀ (by positivity : (v:ℂ) ≠ 0),
      smul_inv_smul₀ (by positivity : (v:ℂ) ≠ 0)]
    have h : A + V = B + U := by rw [add_comm B U]; exact sub_eq_sub_iff_add_eq_add.mp he'
    rw [← add_assoc, ← add_assoc, h]

lemma Family.blocks (ha : Family A) : (blockDiagonal A).PosSemidef := by
  choose G hg using fun o => QGapFee.factor _ (ha.1 o)
  have he : blockDiagonal A = blockDiagonal G * (blockDiagonal G)ᴴ := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext hg)
  rw [he]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq Z] in
lemma Family.tr (ha : Family A) : (blockDiagonal A).trace = 1 := by
  rw [trace_blockDiagonal, ← trace_sum, ha.2]

theorem same_marginal (ha : Family A) (hb : Family B) (hs : ∑ o, A o = ∑ o, B o)
    (D : O → Matrix Z Z ℝ) (hd : ∀ o, (D o).IsHermitian)
    (he : ∀ o, asComplex (D o) = A o - B o)
    {v : ℝ} (hv : 0 < v) (hc : ∑ o, QGapHash.traceNorm (hd o) ≤ 2*v) :
    (∑ o, vn (B o)) - (∑ o, vn (A o)) ≤
      v * Real.log (Fintype.card O) + (1+v)*Real.binEntropy (v/(1+v)) := by
  obtain ⟨P,Q,hp,hq,hs',he'⟩ := corrections ha hs D hd he hv hc
  have hm := congrArg blockDiagonal he'
  rw [blockDiagonal_add, blockDiagonal_add, blockDiagonal_smul, blockDiagonal_smul] at hm
  have h := compare_mixed ha.blocks hb.blocks hp.blocks hq.blocks
    ha.tr hb.tr hp.tr hq.tr hv hm
  rw [vn_blocks A ha.1, vn_blocks B hb.1, vn_blocks P hp.1, vn_blocks Q hq.1] at h
  have h1 := (QGapFee.label_cost P hp.1 hp.2).1
  have h2 := (QGapFee.label_cost Q hq.1 hq.2).2
  rw [hs'] at h1
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith only [h1,h2]) hv.le) le_rfl)

#print axioms same_marginal
end Equal
end QGapCompiler
