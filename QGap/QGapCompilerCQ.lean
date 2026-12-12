import QGapCompilerEqual

/-! Classical fibers and their genuine subnormalized quantum blocks.
This identification includes outcomes with no preimages. -/
noncomputable section
open Matrix Finset QGap.Activity QGap.Perfect
open QGapNoise (Law)
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section Ensemble
variable {I X Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z] [DecidableEq Z]

lemma physical_density {M : State I} (h : Physical M) :
    (complexify M).PosSemidef ∧ (complexify M).trace = 1 := by
  obtain ⟨T,ht,P,v,hv,he⟩ := h
  let F : T → Matrix (Basis I) Unit ℂ := fun u => Matrix.of fun i _ => (v u i : ℂ)
  have hs : complexify M = ∑ u, (P.p u : ℂ) • (F u * (F u)ᴴ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp [complexify,he,Law.E,Law.raw,F,Matrix.mul_apply]
  rw [hs]
  refine ⟨posSemidef_sum _ fun u _ =>
    psd_scale (posSemidef_self_mul_conjTranspose _) (P.nn u),?_⟩
  have ht' (u : T) : (F u * (F u)ᴴ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      F, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, Fintype.sum_unique,
      ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  simp only [Matrix.trace_sum, Matrix.trace_smul, ht', smul_eq_mul,
    mul_one, ← Complex.ofReal_sum, P.total, Complex.ofReal_one]

def cqM (P : Law X) (g : X → Z) (M : X → State I) (z : Z) : ComplexState I :=
  Matrix.of fun i j => (cqBlock P g M z i j : ℂ)

def fiberMass (P : Law X) (g : X → Z) (z : Z) :=
  P.mass (univ.filter fun x => g x = z)

omit [Fintype I] [DecidableEq I] [Fintype Z] in
lemma cqM_sum (P : Law X) (g : X → Z) (M : X → State I) (z : Z) :
    cqM P g M z = ∑ x ∈ univ.filter (fun x => g x = z), (P.p x : ℂ) • complexify (M x) := by
  ext i j
  simp only [cqM, cqBlock, Matrix.of_apply, Law.E, Law.raw,
    QGapHash.hit, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ← sum_filter,
    Complex.ofReal_sum, Complex.ofReal_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, complexify, Matrix.map_apply]

omit [Fintype I] [DecidableEq I] in
lemma cqM_total (P : Law X) (g : X → Z) (M : X → State I) :
    ∑ z, cqM P g M z = complexify (average P M) := by
  ext i j
  simp only [cqM, Matrix.sum_apply, Matrix.of_apply, cqBlock, complexify,
    Matrix.map_apply, average, Law.E, Law.raw, ← Complex.ofReal_sum]
  rw [sum_comm]
  simp only [← mul_sum, ← sum_mul, QGapHash.sum_hit, one_mul]

omit [Fintype Z] in
lemma cqM_tr (P : Law X) (g : X → Z) (M : X → State I) (hm : ∀ x, Physical (M x))
    (z : Z) :
    (cqM P g M z).trace = (fiberMass P g z : ℂ) := by
  rw [cqM_sum, Matrix.trace_sum]
  simp only [Matrix.trace_smul, fun x => (physical_density (hm x)).2,
    smul_eq_mul, mul_one, fiberMass, Law.mass, Complex.ofReal_sum]

lemma cqM_family (P : Law X) (g : X → Z) (M : X → State I) (hm : ∀ x, Physical (M x)) :
    Family (cqM P g M) := by
  constructor
  · intro z
    rw [cqM_sum]
    exact posSemidef_sum _ fun x _ => psd_scale (physical_density (hm x)).1 (P.nn x)
  · rw [Matrix.trace_sum]
    simp only [cqM_tr P g M hm, ← Complex.ofReal_sum, fiberMass, Law.mass, sum_filter]
    rw [sum_comm]
    simp [P.total]

omit [Fintype Z] in
lemma cqM_zero (P : Law X) (g : X → Z) (M : X → State I) (z : Z) (h : fiberMass P g z = 0) :
    vn (cqM P g M z) = 0 := by
  have hz : cqM P g M z = QGapCollision.ref (fun _ => 0) := by
    rw [cqM_sum, sum_eq_zero]
    · simp [QGapCollision.ref]
    intro x hx
    have ht := single_le_sum (f := P.p) (fun y _ => P.nn y) hx
    have he : P.p x = 0 := le_antisymm (ht.trans h.le) (P.nn x)
    rw [he, Complex.ofReal_zero, zero_smul]
  rw [hz, vn_diag]
  simp

omit [Fintype I] [DecidableEq I] [Fintype Z] in
lemma posterior_block (P : Law X) (g : X → Z) (M : X → State I)
    (x : X) (hx : 0 < P.p x) :
    complexify (average (restrict P (symbolCell g) x) M) =
      (((fiberMass P g (g x))⁻¹ : ℝ) : ℂ) • cqM P g M (g x) := by
  ext i j
  rw [complexify, average, Matrix.map_apply, Matrix.of_apply, restrict_E _ _ hx]
  simp only [Matrix.smul_apply, smul_eq_mul, cqM, cqBlock, QGapHash.hit, Matrix.of_apply,
    Law.μ, Law.E, Law.raw, fiberMass, symbolCell, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero, ← sum_filter, div_eq_inv_mul, Complex.ofReal_mul]

omit [Fintype Z] in
/-- Unnormalized entropy of a classical-quantum block equals its
probability times the entropy of the normalized posterior minus log
of the probability. -/
lemma cqM_term (P : Law X) (g : X → Z) (M : X → State I) (hm : ∀ x, Physical (M x))
    (x : X) (hx : 0 < P.p x) :
    -Real.log (P.mass ((symbolCell g).cell x)) / Real.log 2 +
      perfectEntropy.bits (average (restrict P (symbolCell g) x) M) =
        bits (vn (cqM P g M (g x)) / fiberMass P g (g x)) := by
  let t := fiberMass P g (g x)
  have ht : 0 < t := P.pos_cell (symbolCell g) hx
  have ha : (cqM P g M (g x)).PosSemidef := by
    rw [cqM_sum]
    exact posSemidef_sum _ fun y _ => psd_scale (physical_density (hm y)).1 (P.nn y)
  change -Real.log t / Real.log 2 +
    bits (vn (complexify (average (restrict P (symbolCell g) x) M))) = _
  rw [posterior_block P g M x hx, vn_scale _ ha (inv_pos.mpr ht),
    cqM_tr P g M hm, Complex.ofReal_re, Real.log_inv]
  change -Real.log t / Real.log 2 + bits (t⁻¹ * vn (cqM P g M (g x)) -
    t⁻¹ * t * -Real.log t) = bits (vn (cqM P g M (g x)) / t)
  rw [inv_mul_cancel₀ ht.ne', div_eq_inv_mul (vn _)]
  unfold bits
  ring

theorem cq_vn (P : Law X) (g : X → Z) (M : X → State I) (hm : ∀ x, Physical (M x)) :
    cq perfectEntropy P g M =
      bits ((∑ z, vn (cqM P g M z)) - vn (∑ z, cqM P g M z)) := by
  have h (z : Z) : ∑ x, (if g x = z then P.p x *
      bits (vn (cqM P g M z) / fiberMass P g z) else 0) = bits (vn (cqM P g M z)) := by
    rw [← sum_filter, ← sum_mul]
    change fiberMass P g z * _ = _
    by_cases h : fiberMass P g z = 0
    · simp [h,cqM_zero P g M z h,bits]
    unfold bits
    rw [← mul_div_assoc, mul_div_cancel₀ _ h]
  have hh := sum_congr (s₁ := univ) rfl fun z _ => h z
  rw [sum_comm] at hh
  simp only [sum_ite_eq, mem_univ, ite_true] at hh
  rw [cq,cqM_total]
  rw [P.E_congr (f := fun x => -Real.log (P.mass ((symbolCell g).cell x)) / Real.log 2 +
    perfectEntropy.bits (average (restrict P (symbolCell g) x) M)) (cqM_term P g M hm)]
  unfold Law.E Law.raw
  rw [hh]
  change (∑ z, bits (vn (cqM P g M z))) - bits (vn (complexify (average P M))) = _
  simp only [bits, ← sum_div, sub_div]

#print axioms cq_vn
end Ensemble
end QGapCompiler
