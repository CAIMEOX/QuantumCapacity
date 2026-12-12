import QGapRelSpectral
import QGapRelPartial

/-!
# The relative entropy of a bipartite matrix and its lifted marginal

This calculation uses the original basis of the left factor and the
eigenbasis of the marginal on the right. Positivity gives the support
condition by summing nonnegative diagonal entries. No normalization
or strict positivity is used.
-/
noncomputable section
open Matrix Finset QGapCompiler QGapCollision
open scoped ComplexOrder Kronecker
namespace QGapRel

lemma trL_psd {L Z : Type*} [Fintype L] {A : Matrix (L × Z) (L × Z) ℂ}
    (ha : A.PosSemidef) : (trL A).PosSemidef := by
  have he : trL A = ∑ l : L, A.submatrix (Prod.mk l) (Prod.mk l) := by
    ext i j
    simp only [trL, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun _ _ => ha.submatrix _

section Spectrum
variable (L : Type*) [Fintype L] [DecidableEq L] {Z : Type*} [Fintype Z] [DecidableEq Z]

def liftSpec (T : Spec Z) : Spec (L × Z) where
  V := (1 : Matrix L L ℂ) ⊗ₖ T.V
  q := fun j => T.q j.2
  unit := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      T.unit, Matrix.one_mul, one_kronecker_one]
  inv := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      T.inv, Matrix.one_mul, one_kronecker_one]
  nonneg j := T.nonneg j.2

lemma liftSpec_mat (T : Spec Z) :
    (liftSpec L T).mat = (1 : Matrix L L ℂ) ⊗ₖ T.mat := by
  have he : ref (liftSpec L T).q = (1 : Matrix L L ℂ) ⊗ₖ ref T.q := by
    rw [← Matrix.diagonal_one, ref, ref, Matrix.diagonal_kronecker_diagonal]
    simp only [liftSpec, one_mul]
  rw [Spec.mat, he]
  change ((1 : Matrix L L ℂ) ⊗ₖ T.V) * (1 ⊗ₖ ref T.q) * (1 ⊗ₖ T.V)ᴴ = _
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rfl

end Spectrum

section Marginal
variable {L Z : Type*} [Fintype L] [DecidableEq L] [Fintype Z]

lemma trL_left (B : Matrix Z Z ℂ) (A : Matrix (L × Z) (L × Z) ℂ) :
    trL (((1 : Matrix L L ℂ) ⊗ₖ B) * A) = B * trL A := by
  ext i j
  simp only [trL, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, zero_mul, one_mul,
    mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]

lemma trL_right (B : Matrix Z Z ℂ) (A : Matrix (L × Z) (L × Z) ℂ) :
    trL (A * ((1 : Matrix L L ℂ) ⊗ₖ B)) = trL A * B := by
  ext i j
  simp only [trL, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, zero_mul, one_mul,
    mul_ite, mul_zero, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]

variable [DecidableEq Z] {A : Matrix (L × Z) (L × Z) ℂ} (ha : A.PosSemidef)

def marginalSpec (ha : A.PosSemidef) := liftSpec L (spec (trL_psd ha))

lemma marginalSpec_mat :
    (marginalSpec ha).mat = (1 : Matrix L L ℂ) ⊗ₖ trL A := by
  rw [marginalSpec, liftSpec_mat, spec_mat]

lemma marginal_diag (j : Z) :
    (∑ l, (((marginalSpec ha).Vᴴ * A * (marginalSpec ha).V) (l,j) (l,j)).re) =
      (spec (trL_psd ha)).q j := by
  rw [← Complex.re_sum]
  let V := (spec (trL_psd ha)).V
  change (trL (((1 : Matrix L L ℂ) ⊗ₖ V)ᴴ * A * ((1 : Matrix L L ℂ) ⊗ₖ V)) j j).re = _
  rw [conjTranspose_kronecker, conjTranspose_one, trL_right, trL_left]
  have he : Vᴴ * trL A * V = ref (spec (trL_psd ha)).q :=
    spectral_diag (trL_psd ha).isHermitian
  rw [he, ref, Matrix.diagonal_apply_eq, Complex.ofReal_re]

lemma marginal_support : support A (marginalSpec ha) := by
  rintro ⟨l,j⟩ hz
  have hn (k : L) :
      0 ≤ (((marginalSpec ha).Vᴴ * A * (marginalSpec ha).V) (k,j) (k,j)).re :=
    (Complex.nonneg_iff.mp (ha.conjTranspose_mul_mul_same _).diag_nonneg).1
  exact (sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).mp
    ((marginal_diag ha j).trans hz) l (mem_univ _)

theorem D_marginal : D ha (marginalSpec ha) = vn (trL A) - vn A := by
  rw [D_eq, Fintype.sum_prod_type, sum_comm]
  have he (l : L) (j : Z) : (marginalSpec ha).q (l,j) = (spec (trL_psd ha)).q j := rfl
  simp only [he, ← sum_mul, marginal_diag]
  rw [vn_eq (trL_psd ha).isHermitian, QGapProjection.entropy]
  change -vn A - _ = -(∑ j, (spec (trL_psd ha)).q j * Real.log ((spec (trL_psd ha)).q j)) - vn A
  ring

#print axioms marginal_support
#print axioms D_marginal
end Marginal
end QGapRel
