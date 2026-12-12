import QGapRelPartial

/-!
# Quadratic tests for a partial trace and a mixture

An operator on L × K is tensored with the identity on F. Its adjoint
and both quadratic products lift exactly, even after the reference has
been formed from the left marginal. This gives the required test for
each summand of a mixture, with one common operator for all labels.
-/
noncomputable section
open Matrix Finset
open scoped ComplexOrder Kronecker
namespace QGapRel

section Discard
variable {L K F : Type*} [Fintype F] {A : Matrix (L × K × F) (L × K × F) ℂ}

lemma trF_psd (ha : A.PosSemidef) : (trF A).PosSemidef := by
  let e (f : F) (i : L × K) := (i.1,i.2,f)
  have he : trF A = ∑ f : F, A.submatrix (e f) (e f) := by
    ext i j
    simp only [trF, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply, e]
  rw [he]
  exact Matrix.posSemidef_sum _ fun _ _ => ha.submatrix _

lemma trF_trace [Fintype L] [Fintype K] (A : Matrix (L × K × F) (L × K × F) ℂ) :
    (trF A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, trF, Matrix.of_apply]

lemma trF_reference [Fintype L] [DecidableEq L]
    (A : Matrix (L × K × F) (L × K × F) ℂ) :
    trF ((1 : Matrix L L ℂ) ⊗ₖ trL A) = (1 : Matrix L L ℂ) ⊗ₖ trL (trF A) := by
  ext ⟨l,i⟩ ⟨m,j⟩
  simp only [trF, trL, Matrix.of_apply, Matrix.kronecker_apply, mul_sum]
  rw [sum_comm]

end Discard

section Lift
variable {L K : Type*} (F : Type*) [DecidableEq F]
    (X Y : Matrix (L × K) (L × K) ℂ)

/-- X tensored with the identity, in right-associated coordinates. -/
def liftF : Matrix (L × K × F) (L × K × F) ℂ :=
  Matrix.of fun i j => if i.2.2 = j.2.2 then X (i.1,i.2.1) (j.1,j.2.1) else 0

lemma liftF_adj : (liftF F X)ᴴ = liftF F Xᴴ := by
  ext ⟨l,i,f⟩ ⟨m,j,g⟩
  by_cases h : f = g
  · simp [liftF, h]
  · simp [liftF, h, Ne.symm h]

variable [Fintype L] [Fintype K] [Fintype F]

lemma liftF_mul : liftF F X * liftF F Y = liftF F (X * Y) := by
  ext ⟨l,i,f⟩ ⟨m,j,g⟩
  simp only [liftF, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases h : f = g
  · simp only [h, ite_true]
  · simp [h]

lemma trace_liftF (A : Matrix (L × K × F) (L × K × F) ℂ) :
    (liftF F X * A).trace = (X * trF A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, liftF, trF, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_comm

lemma Q_cyclic {Z : Type*} [Fintype Z] (s : ℝ) (A B X : Matrix Z Z ℂ) :
    Q s A B X = 2 * (Xᴴ * A).trace.re - (1-s) * (X * Xᴴ * B).trace.re -
      s * (Xᴴ * X * A).trace.re := by
  rw [Q, Matrix.trace_mul_cycle Xᴴ B X, Matrix.mul_assoc A Xᴴ X,
    Matrix.trace_mul_comm A]

lemma Q_liftF (s : ℝ) (A B : Matrix (L × K × F) (L × K × F) ℂ) :
    Q s A B (liftF F X) = Q s (trF A) (trF B) X := by
  simp only [Q_cyclic, liftF_adj, liftF_mul, trace_liftF]

end Lift

section Mixture
variable {W L K F : Type*} [Fintype W] [Fintype L] [Fintype K] [Fintype F]
    (w : W → ℝ) (A : W → Matrix (L × K × F) (L × K × F) ℂ)

omit [Fintype L] [Fintype K] in
lemma dropMean_psd (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, (A i).PosSemidef) :
    (dropMean w A).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ =>
    (trF_psd (ha i)).smul (Complex.zero_le_real.mpr (hw i))

lemma dropMean_trace :
    (dropMean w A).trace.re = ∑ i, w i * (A i).trace.re := by
  simp only [dropMean, Matrix.trace_sum, Matrix.trace_smul, trF_trace, smul_eq_mul,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

omit [Fintype K] in
lemma dropMean_reference [DecidableEq L] :
    ((1 : Matrix L L ℂ) ⊗ₖ trL (dropMean w A)) =
      ∑ i, (w i : ℂ) • trF ((1 : Matrix L L ℂ) ⊗ₖ trL (A i)) := by
  simp only [trF_reference]
  ext ⟨l,a⟩ ⟨m,b⟩
  simp only [trL, Matrix.of_apply, dropMean, Matrix.kronecker_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => mul_left_comm _ _ _

lemma Q_sum {Z : Type*} [Fintype Z] (M N : W → Matrix Z Z ℂ) (s : ℝ)
    (X : Matrix Z Z ℂ) :
    Q s (∑ i, (w i : ℂ) • M i) (∑ i, (w i : ℂ) • N i) X =
    ∑ i, w i * Q s (M i) (N i) X := by
  simp only [Q_cyclic, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma Q_dropMean [DecidableEq L] [DecidableEq F] (s : ℝ)
    (X : Matrix (L × K) (L × K) ℂ) :
    Q s (dropMean w A) ((1 : Matrix L L ℂ) ⊗ₖ trL (dropMean w A)) X =
      ∑ i, w i * Q s (A i) ((1 : Matrix L L ℂ) ⊗ₖ trL (A i)) (liftF F X) := by
  rw [dropMean_reference, dropMean, Q_sum]
  simp only [Q_liftF]

#print axioms Q_dropMean
end Mixture
end QGapRel
