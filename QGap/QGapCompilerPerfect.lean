import QGapCompilerSpectral

/-! No positivity premise is needed for the symmetric trace-one
version of the tensor and spectral rules used by the honest signals. -/
noncomputable section
open Matrix Finset QGapProjection QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section Entropy
variable {I D : Type*} [DecidableEq I] [Fintype I] [Fintype D]

omit [Fintype I] in
lemma neg_prod (s : Finset I) (p : I → ℝ) :
    Real.negMulLog (∏ i ∈ s, p i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, p j) * Real.negMulLog (p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [prod_insert hk, Real.negMulLog_mul, ih, sum_insert hk, erase_insert hk, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have he : i ≠ k := fun h => hk (h ▸ hi)
    rw [erase_insert_of_ne he.symm, prod_insert (fun h => hk (mem_erase.mp h).2), mul_assoc]

lemma tensor_neg (p : I → D → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ x : I → D, Real.negMulLog (∏ i, p i (x i)) =
      ∑ i, ∑ a, Real.negMulLog (p i a) := by
  simp_rw [neg_prod]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let g : I → D → ℝ := fun j a => if j = i then Real.negMulLog (p j a) else p j a
  have h (x : I → D) : ∏ j, g j (x j) =
      (∏ j ∈ univ.erase i, p j (x j)) * Real.negMulLog (p i (x i)) := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    · exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    · simp [g]
  simp_rw [← h]
  rw [← Fintype.prod_sum g, ← prod_erase_mul _ _ (mem_univ i)]
  have e : ∏ j ∈ univ.erase i, ∑ a, g j a = 1 := by
    refine prod_eq_one fun j hj => ?_
    simp only [g, ite_eq_right (mem_erase.mp hj).1, hp]
  rw [e, one_mul]
  simp only [g, ite_true]

end Entropy

section Tensor
variable {I D B U : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype U] [DecidableEq U]

/-- Tensor the spectral bases and embed with a fixed pure padding
coordinate, allowing the full basis to be arbitrarily reordered. -/
def tensorFrame (e : U ≃ B × (I → D)) (z : B) (V : I → Matrix D D ℂ) :
    Matrix U (I → D) ℂ := Matrix.of fun r x =>
  if (e r).1 = z then ∏ i, V i ((e r).2 i) (x i) else 0

omit [DecidableEq U] in
lemma tensorFrame_iso (e : U ≃ B × (I → D)) (z : B) (V : I → Matrix D D ℂ)
    (hv : ∀ i, (V i)ᴴ * V i = 1) :
    (tensorFrame e z V)ᴴ * tensorFrame e z V = 1 := by
  ext x y
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_eq_single z]
  · simp only [tensorFrame, Matrix.of_apply, Matrix.conjTranspose_apply, Equiv.apply_symm_apply,
      ite_true, star_prod, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => star (V i a (x i)) * V i a (y i))]
    have h (i : I) : ∑ a, star (V i a (x i)) * V i a (y i) =
        if x i = y i then 1 else 0 := by
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix D D ℂ => M (x i) (y i)) (hv i)
    simp only [h, prod_ite_zero, mem_univ, forall_const, prod_const_one, ← funext_iff,
      Matrix.one_apply]
  · intro b _ hb
    simp [tensorFrame, hb]
  · simp

omit [DecidableEq U] [Fintype U] [Fintype B] in
lemma tensorFrame_form (e : U ≃ B × (I → D)) (z : B) (V : I → Matrix D D ℂ)
    (p : I → D → ℝ) (r c : U) :
    (tensorFrame e z V * ref (fun x : I → D => ∏ i, p i (x i)) * (tensorFrame e z V)ᴴ) r c =
      (if (e r).1 = z ∧ (e c).1 = z then 1 else 0) *
        ∏ i, (V i * ref (p i) * (V i)ᴴ) ((e r).2 i) ((e c).2 i) := by
  rw [Matrix.mul_apply]
  simp only [ref, Matrix.mul_diagonal, Matrix.conjTranspose_apply, tensorFrame, Matrix.of_apply]
  by_cases hr : (e r).1 = z
  · by_cases hc : (e c).1 = z
    · simp only [hr, hc, ite_true, and_self, one_mul, star_prod, Complex.ofReal_prod,
        ← prod_mul_distrib]
      have h := Fintype.prod_sum (fun i a =>
        V i ((e r).2 i) a * (p i a : ℂ) * star (V i ((e c).2 i) a))
      rw [← h]
      refine prod_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    · simp [hc]
  · simp [hr]

/-- Entropy of the tensor product with a jointly permuted basis.
The Hermitian matrices may be singular or indefinite. -/
theorem vn_tensor (e : U ≃ B × (I → D)) (z : B) (M : Matrix U U ℂ)
    (A : I → Matrix D D ℂ) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace.re = 1)
    (he : ∀ r c, M r c = (if (e r).1 = z ∧ (e c).1 = z then 1 else 0) *
      ∏ i, A i ((e r).2 i) ((e c).2 i)) :
    vn M = ∑ i, vn (A i) := by
  let p := fun i => (ha i).eigenvalues
  let V : I → Matrix D D ℂ := fun i => (ha i).eigenvectorUnitary
  have hp (i) : ∑ a, p i a = 1 := (total_eigs (ha i)).trans (ht i)
  have hv (i) : (V i)ᴴ * V i = 1 := Unitary.coe_star_mul_self _
  have hf (i) : V i * ref (p i) * (V i)ᴴ = A i := (ha i).spectral_theorem.symm
  have h : M = tensorFrame e z V * ref (fun x : I → D => ∏ i, p i (x i)) *
      (tensorFrame e z V)ᴴ := by
    ext r c
    rw [tensorFrame_form, he]
    simp only [hf]
  rw [h, vn_rect _ (tensorFrame_iso e z V hv), tensor_neg p hp]
  exact sum_congr rfl fun i _ => by rw [← hf i, vn_rect _ (hv i)]

end Tensor

section Perfect
open QGap.Perfect QGap.Activity

/-- Concrete realization of the pair and tensor entropy interface. -/
def perfectEntropy : Entropy where
  bits M := bits (vn (asComplex M))
  spectral M hm d hd := by rw [characteristic_vn M hm.symm d hd]; rfl
  tensor e z M A ha he := by
    have hh (i) : (asComplex (A i)).IsHermitian := asComplex_hermitian (ha i).symm
    have ht (i) : (asComplex (A i)).trace.re = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, asComplex_apply, Complex.re_sum,
        Complex.ofReal_re]
      exact (ha i).tr
    have h (r c) : asComplex M r c =
        (if (e r).1 = z ∧ (e c).1 = z then 1 else 0) *
          ∏ i, asComplex (A i) ((e r).2 i) ((e c).2 i) := by
      simp only [asComplex_apply, he, Complex.ofReal_mul, Complex.ofReal_prod,
        apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    rw [vn_tensor e z _ _ hh ht h]
    simp only [bits, sum_div]

lemma perfect_agrees {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : MatrixEntropy I) (h : ∀ M, H.bits M = bits (vn M)) :
    Agrees perfectEntropy H.principles := by
  intro M _
  exact h (complexify M)

#print axioms vn_tensor
#print axioms perfectEntropy
#print axioms perfect_agrees
end Perfect
end QGapCompiler
