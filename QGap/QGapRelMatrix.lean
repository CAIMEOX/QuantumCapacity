import QGapRelSpectral

/-!
# Resolvent variational formula in the two spectral bases

The change of coordinates puts the left multiplication operator in
the basis of the reference and the right one in the basis of the input.
Each matrix entry can then be optimized independently.
-/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapRel

def denom (s p q : ℝ) := s*p + (1-s)*q

def term (s p q : ℝ) (u x : ℂ) : ℝ :=
  2 * p * (u * conj x).re - denom s p q * Complex.normSq x

def value (s p q : ℝ) (u : ℂ) : ℝ :=
  Complex.normSq u * p * p / denom s p q

def optimizer (s p q : ℝ) (u : ℂ) : ℂ :=
  ((p / denom s p q : ℝ) : ℂ) * u

lemma denom_nonneg {s p q : ℝ} (hs : 0 < s) (hs' : s < 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ denom s p q :=
  add_nonneg (mul_nonneg hs.le hp) (mul_nonneg (sub_nonneg.mpr hs'.le) hq)

lemma term_square {s p q : ℝ} (hs : 0 < s) (hs' : s < 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (u x : ℂ) :
    term s p q u x = value s p q u -
      denom s p q * Complex.normSq (optimizer s p q u - x) := by
  by_cases hp' : p = 0
  · simp [term, value, optimizer, hp']
  have hd : 0 < denom s p q := add_pos_of_pos_of_nonneg
    (mul_pos hs (lt_of_le_of_ne hp (Ne.symm hp')))
    (mul_nonneg (sub_nonneg.mpr hs'.le) hq)
  simp only [term, value, optimizer, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_ofReal, mul_assoc, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  field_simp
  ring

section Matrix
variable {Z : Type*} [Fintype Z] [DecidableEq Z]
    (P T : Spec Z) (X Y : Matrix Z Z ℂ)

def coord : Matrix Z Z ℂ := T.Vᴴ * X * P.V

lemma coord_onto : coord P T (T.V * Y * P.Vᴴ) = Y := by
  rw [coord, ← Matrix.mul_assoc, ← Matrix.mul_assoc, T.unit, Matrix.one_mul,
    Matrix.mul_assoc, P.unit, Matrix.mul_one]

lemma pairing :
    (Xᴴ * Y).trace.re =
    ∑ i, ∑ j, (coord P T Y j i * conj (coord P T X j i)).re := by
  have h : (coord P T X)ᴴ * coord P T Y = P.Vᴴ * (Xᴴ * Y) * P.V := by
    simp only [coord, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T.V T.Vᴴ, T.inv, Matrix.one_mul]
  have he : ((coord P T X)ᴴ * coord P T Y).trace = (Xᴴ * Y).trace := by
    rw [h, Matrix.trace_mul_cycle, P.inv, Matrix.one_mul]
  rw [← he, Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm]

lemma coord_own : coord P T P.mat = overlap P T * ref P.q := by
  simp only [coord, Spec.mat, overlap, Matrix.mul_assoc, P.unit, Matrix.mul_one]

lemma coord_left : coord P T (T.mat * X) = ref T.q * coord P T X := by
  simp only [coord, Spec.mat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T.Vᴴ T.V, T.unit, Matrix.one_mul]

lemma coord_right : coord P T (X * P.mat) = coord P T X * ref P.q := by
  simp only [coord, Spec.mat, Matrix.mul_assoc, P.unit, Matrix.mul_one]

lemma Q_formula (s : ℝ) :
    Q s P.mat T.mat X = ∑ i, ∑ j, term s (P.q i) (T.q j)
      (overlap P T j i) (coord P T X j i) := by
  rw [Q, Matrix.mul_assoc Xᴴ T.mat X, Matrix.mul_assoc P.mat Xᴴ X,
    Matrix.trace_mul_comm P.mat, Matrix.mul_assoc Xᴴ X P.mat]
  simp only [pairing P T X, coord_own, coord_left, coord_right, ref,
    Matrix.mul_diagonal, Matrix.diagonal_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [term, denom, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.conj_im, Complex.conj_re]
  ring


def S (s : ℝ) (P T : Spec Z) : ℝ :=
  ∑ i, ∑ j, value s (P.q i) (T.q j) (overlap P T j i)

lemma Q_le {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    Q s P.mat T.mat X ≤ S s P T := by
  rw [Q_formula, S]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [term_square hs hs' (P.nonneg i) (T.nonneg j)]
  exact sub_le_self _ (mul_nonneg (denom_nonneg hs hs' (P.nonneg i) (T.nonneg j))
    (Complex.normSq_nonneg _))

lemma Q_attained {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ X : Matrix Z Z ℂ, Q s P.mat T.mat X = S s P T := by
  let U : Matrix Z Z ℂ := Matrix.of fun j i =>
    optimizer s (P.q i) (T.q j) (overlap P T j i)
  refine ⟨T.V * U * P.Vᴴ, ?_⟩
  rw [Q_formula, S]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [coord_onto, term_square hs hs' (P.nonneg i) (T.nonneg j)]
  simp [U]

#print axioms Q_le
#print axioms Q_attained

end Matrix
end QGapRel
