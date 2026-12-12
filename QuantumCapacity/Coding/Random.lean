import QuantumCapacity.Coding.Phases
import QuantumCapacity.Coding.Local

/-! Finite random maps on a reference. The matrices below are unnormalized.
They are used to select an input state; they are not physically applied as
postselection steps. -/
noncomputable section
namespace QuantumCapacity.Coding

open QIT QGapCollision Phases Finset
open scoped ComplexOrder MatrixOrder Matrix Kronecker ComplexConjugate

variable {R E M : Type*} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]
  [Fintype M] [DecidableEq M]

def project (F : Matrix M R ℂ) (X : CMatrix (R × E)) : CMatrix (M × E) :=
  (F ⊗ₖ (1 : CMatrix E)) * X * (F ⊗ₖ (1 : CMatrix E))ᴴ

omit [DecidableEq R] [DecidableEq M] [Fintype M] in
theorem project_sub (F : Matrix M R ℂ) (X Y : CMatrix (R × E)) :
    project F (X - Y) = project F X - project F Y := by
  simp only [project, Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq R] [DecidableEq M] in
theorem project_pos (F : Matrix M R ℂ) {X : CMatrix (R × E)} (h : X.PosSemidef) :
    (project F X).PosSemidef := h.mul_mul_conjTranspose_same _

omit [DecidableEq R] [DecidableEq M] [Fintype M] in
theorem project_entry (F : Matrix M R ℂ) (X : CMatrix (R × E)) (p q : M × E) :
    project F X p q =
      ∑ i : R, ∑ j : R, F p.1 i * conj (F q.1 j) * X (i,p.2) (j,q.2) := by
  simp only [project, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [apply_ite star, star_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true,
    Complex.star_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def randomMatrix (t : Draw (M × R)) : Matrix M R ℂ := Matrix.of fun m r => key t (m, r)

def center (M : Type*) [DecidableEq M] (X : CMatrix (R × E)) : CMatrix (M × E) :=
  (1 : CMatrix M) ⊗ₖ partialTraceA X

omit [DecidableEq R] [DecidableEq E] in
theorem center_trace (M : Type*) [Fintype M] [DecidableEq M] (X : CMatrix (R × E)) :
    (center M X).trace = Fintype.card M * X.trace := by
  rw [center, Matrix.trace_kronecker, Matrix.trace_one, partialTraceA_trace]

omit [Fintype E] [DecidableEq E] [Fintype M] in
theorem center_entry (X : CMatrix (R × E)) (p q : M × E) :
    center M X p q =
      ∑ i : R, ∑ j : R, (if (p.1,i) = (q.1,j) then (1 : ℂ) else 0) * X (i,p.2) (j,q.2) := by
  by_cases h : p.1 = q.1 <;>
    simp [center, Matrix.one_apply, h, partialTraceA, ite_mul]

theorem project_mean (X : CMatrix (R × E)) (p q : M × E) :
    cav (fun t => project (randomMatrix t) X p q) = center M X p q := by
  simp only [center_entry, project_entry, randomMatrix, Matrix.of_apply,
    cav_sum, cav_mul, pairing_mean]

theorem project_mean_trace (M : Type*) [Fintype M] [DecidableEq M] (X : CMatrix (R × E)) :
    avg (fun t : Draw (M × R) => (project (randomMatrix t) X).trace.re) =
      Fintype.card M * X.trace.re := by
  have ht : cav (fun t : Draw (M × R) => (project (randomMatrix t) X).trace) =
      (center M X).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, cav_sum, project_mean]
  rw [center_trace] at ht
  have h := congrArg Complex.re ht
  simpa only [avg, cav, Complex.div_natCast_re, Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using h

theorem project_variance_entry (X : CMatrix (R × E)) (p q : M × E) :
    avg (fun t : Draw (M × R) => ‖(project (randomMatrix t) X - center M X) p q‖ ^ 2) ≤
      ∑ i : R, ∑ j : R, ‖X (i,p.2) (j,q.2)‖ ^ 2 := by
  have h := variance (fun a : R × R => (p.1,a.1)) (fun a => (q.1,a.2))
    (fun _ _ h₁ h₂ => Prod.ext (Prod.mk.inj h₁).2 (Prod.mk.inj h₂).2)
    (fun a => X (a.1,p.2) (a.2,q.2))
  simp only [Fintype.sum_prod_type, centered_eq, sub_mul, Finset.sum_sub_distrib] at h
  simp only [Matrix.sub_apply, project_entry, center_entry, randomMatrix, Matrix.of_apply]
  exact h

theorem project_variance (M : Type*) [Fintype M] [DecidableEq M] (X : CMatrix (R × E)) :
    avg (fun t => hs (project (randomMatrix t) X - center M X)) ≤
      (Fintype.card M : ℝ) ^ 2 * hs X := by
  simp only [hs, avg_sum]
  refine le_trans (sum_le_sum fun p _ => sum_le_sum fun q _ => project_variance_entry X p q) ?_
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [sq, mul_assoc]
  apply le_of_eq
  congr 2
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

end QuantumCapacity.Coding
end
