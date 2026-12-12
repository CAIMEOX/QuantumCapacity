import QGapSpectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# Covariance formulation of the spectral estimates

This companion verifies that the construction only uses A, B and L
and extends to every real joint positive semidefinite block matrix.
-/

noncomputable section
namespace QGapSpectrum
open Matrix Finset
variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- Spectral cutoff as a function of the covariance itself. -/
def cut (A : Matrix I I ℝ) (t : ℝ) : Matrix I I ℝ := by
  classical
  exact if h : A.IsHermitian then
    let U : Matrix I I ℝ := h.eigenvectorUnitary
    U * diagonal (fun i => if h.eigenvalues i ≤ t then (1 : ℝ) else 0) * Uᵀ
  else 0

omit [Fintype J] [DecidableEq J] in
theorem cut_gram (X : Matrix Ω I ℝ) (t : ℝ) :
    cut (Xᵀ * X) t = (BasisData.gram X).low t := by
  have h : (Xᵀ * X).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self X
  rw [cut, dite_eq_left h]
  rfl

def fromCovariance (A : Matrix I I ℝ) (B : Matrix J J ℝ) (L : Matrix I J ℝ)
    (ρ s : ℝ) := cut A (1+ρ) * L * cut B (1/s)

theorem coeff_fromCovariance (X : Matrix Ω I ℝ) (Y : Matrix Ω J ℝ) (ρ s : ℝ) :
    coeff X Y ρ s = fromCovariance (Xᵀ*X) (Yᵀ*Y) (Xᵀ*Y) ρ s := by
  rw [fromCovariance, cut_gram, cut_gram]
  rfl

/-- In particular, changing the probability-space realization cannot alter
the predictor when the three conditional covariance blocks agree. -/
theorem coeff_congr {Ω' : Type*} [Fintype Ω']
    (X : Matrix Ω I ℝ) (Y : Matrix Ω J ℝ)
    (X' : Matrix Ω' I ℝ) (Y' : Matrix Ω' J ℝ)
    (ha : Xᵀ*X = X'ᵀ*X') (hb : Yᵀ*Y = Y'ᵀ*Y') (hl : Xᵀ*Y = X'ᵀ*Y') (ρ s : ℝ) :
    coeff X Y ρ s = coeff X' Y' ρ s := by
  rw [coeff_fromCovariance, coeff_fromCovariance, ha, hb, hl]

private theorem psd_factor {A : Matrix I I ℝ} (h : A.PosSemidef) :
    ∃ M : Matrix I I ℝ, Mᵀ * M = A := by
  let U : Matrix I I ℝ := h.1.eigenvectorUnitary
  let g : I → ℝ := fun i => √(h.1.eigenvalues i)
  have hg : (fun i => g i * g i) = h.1.eigenvalues := by
    funext i
    rw [← sq]
    exact Real.sq_sqrt (h.eigenvalues_nonneg i)
  have he : A = U * diagonal h.1.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using h.1.spectral_theorem
  refine ⟨diagonal g * Uᵀ, ?_⟩
  rw [transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc U, diagonal_mul_diagonal, hg]
  exact he.symm

private theorem joint_factor {A : Matrix I I ℝ} {B : Matrix J J ℝ} {L : Matrix I J ℝ}
    (h : (fromBlocks A L Lᵀ B).PosSemidef) :
    ∃ (X : Matrix (I ⊕ J) I ℝ) (Y : Matrix (I ⊕ J) J ℝ), Xᵀ*X=A ∧ Yᵀ*Y=B ∧ Xᵀ*Y=L := by
  obtain ⟨M, hm⟩ := psd_factor h
  refine ⟨M.submatrix id Sum.inl, M.submatrix id Sum.inr, ?_, ?_, ?_⟩
  · ext i k
    have he := congrArg (fun T => T (Sum.inl i) (Sum.inl k)) hm
    simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
      fromBlocks_apply₁₁] using he
  · ext j k
    have he := congrArg (fun T => T (Sum.inr j) (Sum.inr k)) hm
    simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
      fromBlocks_apply₂₂] using he
  · ext i j
    have he := congrArg (fun T => T (Sum.inl i) (Sum.inr j)) hm
    simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
      fromBlocks_apply₁₂] using he

/-- Operator, loss and mean-square error bounds for any positive semidefinite
joint covariance. The scalar T is the uncentered target second moment. -/
theorem covariance_bounds {A : Matrix I I ℝ} {B : Matrix J J ℝ} {L : Matrix I J ℝ}
    (h : (fromBlocks A L Lᵀ B).PosSemidef) (hd : ∀ i, A i i ≤ 1)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (T : ℝ) :
    let C := fromCovariance A B L ρ s
    Bound Cᵀ ((1+ρ)/s) ∧
    f2 L - f2 C ≤ (1+1/ρ)*√(f2 (off A))*√(f2 B) + (1+ρ)*s*f2 B ∧
    T + (Cᵀ*A*C).trace - 2*(Cᵀ*L).trace ≤ T - (1-ρ)*f2 C := by
  obtain ⟨X, Y, rfl, rfl, rfl⟩ := joint_factor h
  rw [← coeff_fromCovariance]
  refine ⟨coeff_bound X Y hρ hs, coeff_loss X Y hρ hs hd, ?_⟩
  have hc := coeff_cost X Y (s := s) hρ Y rfl
  rw [f2_sub, f2] at hc
  simp only [transpose_mul, Matrix.mul_assoc] at hc ⊢
  linarith only [hc]

#print axioms coeff_congr
#print axioms covariance_bounds
end QGapSpectrum
