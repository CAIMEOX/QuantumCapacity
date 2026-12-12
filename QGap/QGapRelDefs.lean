import QGapCompilerEntropy

/-!
# Spectral relative entropy for finite complex matrices

All logarithms are natural. Neither matrix has to be normalized. The
second argument carries an arbitrary orthonormal spectral decomposition.
The support hypothesis in the theorems ensures the finite relative entropy
convention even in the presence of kernels.
-/
noncomputable section
open Matrix Finset QGapCompiler QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapRel

structure Spec (Z : Type*) [Fintype Z] [DecidableEq Z] where
  V : Matrix Z Z ℂ
  q : Z → ℝ
  unit : Vᴴ * V = 1
  inv : V * Vᴴ = 1
  nonneg : ∀ j, 0 ≤ q j

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

def Spec.mat (T : Spec Z) : Matrix Z Z ℂ := T.V * ref T.q * T.Vᴴ

def spec {A : Matrix Z Z ℂ} (ha : A.PosSemidef) : Spec Z where
  V := ha.isHermitian.eigenvectorUnitary
  q := ha.isHermitian.eigenvalues
  unit := Unitary.coe_star_mul_self ha.isHermitian.eigenvectorUnitary
  inv := Unitary.coe_mul_star_self ha.isHermitian.eigenvectorUnitary
  nonneg := ha.eigenvalues_nonneg

def support (A : Matrix Z Z ℂ) (T : Spec Z) : Prop :=
  ∀ j, T.q j = 0 → ((T.Vᴴ * A * T.V) j j).re = 0

/-- The row index belongs to the reference basis, the column to the
first matrix. Its entry is the inner product of the two eigenvectors. -/
def overlap (P T : Spec Z) : Matrix Z Z ℂ := T.Vᴴ * P.V

/-- The spectral sum is used only on compatible supports. -/
def D {A : Matrix Z Z ℂ} (ha : A.PosSemidef) (T : Spec Z) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (overlap (spec ha) T j i) * (spec ha).q i *
    (Real.log ((spec ha).q i) - Real.log (T.q j))

omit [DecidableEq Z] in
def Q (s : ℝ) (A B X : Matrix Z Z ℂ) : ℝ :=
  2 * (Xᴴ * A).trace.re - (1-s) * (Xᴴ * B * X).trace.re - s * (A * Xᴴ * X).trace.re

end QGapRel

#print axioms QGapRel.D
#print axioms QGapRel.Q
