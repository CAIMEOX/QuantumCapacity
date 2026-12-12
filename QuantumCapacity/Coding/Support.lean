import QuantumCapacity.Coding.Random

/-! Support-sensitive conversion from a Hilbert--Schmidt moment to trace
distance. The environment dimension is the trace of its typical projector. -/
noncomputable section
namespace QuantumCapacity.Coding

open QIT QGapCollision Finset
open scoped ComplexOrder MatrixOrder Matrix Kronecker

variable {R E M : Type*} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]
  [Fintype M] [DecidableEq M]

omit [DecidableEq E] in
theorem hs_trace_pair (X Y : CMatrix E) : ‖(X * Y).trace‖ ^ 2 ≤ hs X * hs Y := by
  have ht : (X * Y).trace = ∑ p : E × E, X p.1 p.2 * Y p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [ht]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun p : E × E => ‖X p.1 p.2‖)
    (fun p => ‖Y p.2 p.1‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine h.trans_eq ?_
  simp only [Fintype.sum_prod_type, hs]
  rw [sum_comm (f := fun i j => ‖Y j i‖ ^ 2)]

theorem hs_right_unitary (X : CMatrix E) (U : Matrix.unitaryGroup E ℂ) :
    hs (X * (U : CMatrix E)) = hs X := by
  have h : (U : CMatrix E) * (U : CMatrix E)ᴴ = 1 := U.property.2
  rw [← hs_trace_re, ← hs_trace_re X, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc X _ (U : CMatrix E)ᴴ, h, Matrix.mul_one]

theorem hs_eq (X : CMatrix E) : hs X = hilbertSchmidtSq X := by
  rw [← hs_trace_re, hilbertSchmidtSq, Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm]

theorem supported_traceNorm (P X : CMatrix E) (hp : P.IsHermitian) (hi : P * P = P)
    (hx : P * X = X) : traceNorm X ^ 2 ≤ P.trace.re * hs X := by
  obtain ⟨U, hu⟩ := traceNorm_variational_exists_unitary_abs_trace X
  have h := hs_trace_pair P (X * (U : CMatrix E))
  have he : hs P = P.trace.re := by rw [← hs_trace_re, hp.eq, hi]
  rw [he, hs_right_unitary, ← Matrix.mul_assoc, hx] at h
  rw [← hu]
  exact h

def onEnv (R : Type*) [DecidableEq R] (P : CMatrix E) : CMatrix (R × E) :=
  (1 : CMatrix R) ⊗ₖ P

omit [DecidableEq E] in
theorem onEnv_trace (R : Type*) [Fintype R] [DecidableEq R] (P : CMatrix E) :
    (onEnv R P).trace.re = (Fintype.card R : ℝ) * P.trace.re := by
  simp [onEnv, Matrix.trace_kronecker, Matrix.trace_one, Complex.mul_re]

omit [DecidableEq E] in
theorem onEnv_idem (R : Type*) [Fintype R] [DecidableEq R] {P : CMatrix E} (h : P * P = P) :
    onEnv R P * onEnv R P = onEnv R P := by
  rw [onEnv, ← Matrix.mul_kronecker_mul, h, Matrix.one_mul]

omit [DecidableEq E] in
theorem onEnv_pos (R : Type*) [Fintype R] [DecidableEq R] {P : CMatrix E} (h : P.PosSemidef) :
    (onEnv R P).PosSemidef :=
  (Matrix.PosSemidef.one : (1 : CMatrix R).PosSemidef).kronecker h

theorem project_support (F : Matrix M R ℂ) (P : CMatrix E) (X : CMatrix (R × E))
    (h : onEnv R P * X = X) : onEnv M P * project F X = project F X := by
  have hw : onEnv M P * (F ⊗ₖ (1 : CMatrix E)) = (F ⊗ₖ (1 : CMatrix E)) * onEnv R P := by
    simp only [onEnv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [project, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw,
    Matrix.mul_assoc _ (onEnv R P), h]

omit [DecidableEq E] in
theorem onEnv_entry (P : CMatrix E) (X : CMatrix (R × E)) (p q : R × E) :
    (onEnv R P * X) p q = ∑ i, P p.2 i * X (p.1,i) q := by
  simp [onEnv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

omit [DecidableEq E] in
theorem partial_onEnv (P : CMatrix E) (X : CMatrix (R × E)) :
    partialTraceA (onEnv R P * X) = P * partialTraceA X := by
  ext i j
  simp only [partialTraceA, onEnv_entry]
  simp only [Matrix.mul_apply, partialTraceA, Finset.mul_sum]
  rw [sum_comm]

omit [DecidableEq E] in
theorem center_support (M : Type*) [Fintype M] [DecidableEq M] (P : CMatrix E) (X : CMatrix (R × E))
    (h : onEnv R P * X = X) : onEnv M P * center M X = center M X := by
  rw [onEnv, center, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← partial_onEnv, h]

theorem mean_sq_traceNorm (M : Type*) [Fintype M] [DecidableEq M]
    (X : CMatrix (R × E)) (P : CMatrix E) (hp : P.PosSemidef) (hi : P * P = P)
    (hx : onEnv R P * X = X) :
    avg (fun t => traceNorm (project (randomMatrix t) X - center M X) ^ 2) ≤
      (Fintype.card M : ℝ) ^ 2 * (Fintype.card M * P.trace.re * hilbertSchmidtSq X) := by
  let Y := fun t => project (randomMatrix t) X - center M X
  have h : ∀ t, traceNorm (Y t) ^ 2 ≤ (Fintype.card M * P.trace.re) * hs (Y t) := by
    intro t
    have hY : onEnv M P * Y t = Y t := by
      unfold Y
      rw [Matrix.mul_sub, project_support _ P X hx, center_support _ P X hx]
    rw [← onEnv_trace]
    exact supported_traceNorm _ _ (onEnv_pos M hp).isHermitian (onEnv_idem M hi) hY
  have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card M))
    (Complex.nonneg_iff.mp hp.trace_nonneg).1
  refine (avg_mono h).trans ?_
  rw [avg, ← Finset.mul_sum, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (project_variance M X) hpos).trans_eq ?_
  rw [hs_eq]
  ring

end QuantumCapacity.Coding
end
