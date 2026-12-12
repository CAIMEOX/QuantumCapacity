import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Low spectral predictors, Q8.2

All matrices are real and rectangular. A and B are the two Gram matrices
of the centered variables, represented with square-root weights. The loss
from removing the high eigenspaces of A is controlled by Frobenius
Cauchy--Schwarz on the common sample space, so there is no inverse of a
covariance matrix and no rank assumption.
-/

noncomputable section
open Matrix Finset
namespace QGapSpectrum
variable {I J K Ω : Type*}

/-- Squared Frobenius norm. -/
def f2 [Fintype I] [Fintype J] (M : Matrix I J ℝ) : ℝ := (Mᵀ * M).trace

def v2 [Fintype I] (x : I → ℝ) : ℝ := x ⬝ᵥ x

def Bound [Fintype I] [Fintype J] (M : Matrix I J ℝ) (a : ℝ) : Prop :=
  ∀ x, v2 (M *ᵥ x) ≤ a * v2 x

section
variable [Fintype I] [Fintype J] [Fintype K] [Fintype Ω]

theorem v2_eq (x : I → ℝ) : v2 x = ∑ i, x i ^ 2 := by simp only [v2, dotProduct, sq]
theorem v2_nn (x : I → ℝ) : 0 ≤ v2 x := by rw [v2_eq]; exact sum_nonneg fun _ _ => sq_nonneg _
theorem f2_col (M : Matrix I J ℝ) : f2 M = ∑ j, v2 (M.col j) := by
  simp only [f2, trace, diag_apply, Matrix.mul_apply, transpose_apply, v2, dotProduct, col]
theorem f2_eq (M : Matrix I J ℝ) : f2 M = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [f2_col, v2_eq, col]
  exact sum_comm
theorem f2_nn (M : Matrix I J ℝ) : 0 ≤ f2 M := by
  rw [f2_col]; exact sum_nonneg fun _ _ => v2_nn _
theorem f2_trans (M : Matrix I J ℝ) : f2 Mᵀ = f2 M := by
  rw [f2, transpose_transpose, trace_mul_comm]; rfl

theorem f2_sub (M N : Matrix I J ℝ) :
    f2 (M - N) = f2 M + f2 N - 2*(Mᵀ*N).trace := by
  have ht := trace_transpose (Mᵀ*N)
  rw [transpose_mul, transpose_transpose] at ht
  simp only [f2, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  linarith only [ht]

theorem f2_diag [DecidableEq I] (a : I → ℝ) : f2 (diagonal a) = ∑ i, a i ^ 2 := by
  rw [f2, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
  simp only [sq]

theorem v2_mulVec (M : Matrix I J ℝ) (x : J → ℝ) :
    v2 (M *ᵥ x) = x ⬝ᵥ (Mᵀ*M) *ᵥ x := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem Bound.transp {M : Matrix I J ℝ} {a : ℝ} (h : Bound M a) (ha : 0 ≤ a) : Bound Mᵀ a := by
  intro x
  let y := Mᵀ *ᵥ x
  change v2 y ≤ _
  have hcs : (v2 y)^2 ≤ v2 x * v2 (M *ᵥ y) := by
    have he : v2 y = x ⬝ᵥ M *ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose]; rfl
    rw [he, v2_eq, v2_eq]
    exact sum_mul_sq_le_sq_mul_sq univ x (M *ᵥ y)
  rcases (v2_nn y).eq_or_lt with hy | hy
  · exact hy.symm.le.trans (mul_nonneg ha (v2_nn _))
  apply le_of_mul_le_mul_right _ hy
  linarith only [hcs, mul_le_mul_of_nonneg_left (h y) (v2_nn x)]

theorem Bound.mul {M : Matrix I J ℝ} {N : Matrix J K ℝ} {a b : ℝ}
    (hm : Bound M a) (hn : Bound N b) (ha : 0 ≤ a) : Bound (M*N) (a*b) := by
  intro x
  rw [← mulVec_mulVec, _root_.mul_assoc]
  exact (hm _).trans (mul_le_mul_of_nonneg_left (hn _) ha)

theorem Bound.f2_mul {M : Matrix I J ℝ} {a : ℝ} (hm : Bound M a) (N : Matrix J K ℝ) :
    f2 (M*N) ≤ a * f2 N := by
  rw [f2_col, f2_col, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have he : (M*N).col j = M *ᵥ N.col j := by
    funext i
    simp only [col, transpose_apply, Matrix.mul_apply, mulVec_apply, row, dotProduct]
  rw [he]
  exact hm _

theorem f2_gram (M : Matrix I J ℝ) : f2 (M*Mᵀ) = f2 (Mᵀ*M) := by
  simp only [f2, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm M]
  simp only [Matrix.mul_assoc]

theorem f2_cs (M N : Matrix I J ℝ) : (Mᵀ*N).trace ^ 2 ≤ f2 M * f2 N := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun p : J × I => M p.2 p.1)
    (fun p => N p.2 p.1)
  simpa only [Fintype.sum_prod_type, f2_col, v2_eq, col, trace, diag_apply,
    Matrix.mul_apply, transpose_apply] using h

/-- The trace contraction estimate for arbitrary pairs of real matrices,
including singular conditional covariance. -/
theorem gram_cross (X : Matrix Ω I ℝ) (Y : Matrix Ω J ℝ) :
    f2 (Xᵀ*Y) ^ 2 ≤ f2 (Xᵀ*X) * f2 (Yᵀ*Y) := by
  rw [← f2_gram X, ← f2_gram Y]
  have h := f2_cs (X*Xᵀ) (Y*Yᵀ)
  simp only [transpose_mul, transpose_transpose] at h
  conv_lhs =>
    rw [f2, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm Yᵀ]
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

/-- Remove the diagonal. -/
def off [DecidableEq I] (A : Matrix I I ℝ) := A - diagonal A.diag

theorem f2_off [DecidableEq I] (A : Matrix I I ℝ) :
    f2 A = f2 (off A) + ∑ i, A i i ^ 2 := by
  have ht : (Aᵀ * diagonal A.diag).trace = ∑ i, A i i ^ 2 := by
    simp only [trace, diag_apply, mul_diagonal, transpose_apply, sq]
  rw [off, f2_sub, f2_diag, ht]
  simp only [diag_apply]
  ring

end

/-- One orthogonal eigenbasis and its associated real eigenvalues. -/
structure BasisData [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) where
  U : Matrix I I ℝ
  e : I → ℝ
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1
  eigen : A * U = U * diagonal e

namespace BasisData
variable [Fintype I] [DecidableEq I] [Fintype Ω]

def gram (X : Matrix Ω I ℝ) : BasisData (Xᵀ*X) := by
  have h : (Xᵀ * X).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self X
  let U : Matrix I I ℝ := h.eigenvectorUnitary
  have hl : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hr : U * Uᵀ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self h.eigenvectorUnitary
  refine ⟨U, h.eigenvalues, hl, hr, ?_⟩
  have he : Xᵀ * X = U * diagonal h.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using h.spectral_theorem
  exact (congrArg (fun M => M * U) he).trans (by rw [Matrix.mul_assoc, hl, Matrix.mul_one])

variable {A : Matrix I I ℝ} (b : BasisData A)

def fn (f : I → ℝ) : Matrix I I ℝ := b.U * diagonal f * b.Uᵀ

theorem fn_self : b.fn b.e = A := by
  rw [fn, ← b.eigen, Matrix.mul_assoc, b.right, Matrix.mul_one]

theorem fn_one : b.fn (fun _ => 1) = 1 := by
  rw [fn, diagonal_one, Matrix.mul_one, b.right]

theorem fn_sub (f g : I → ℝ) : b.fn f - b.fn g = b.fn fun i => f i - g i := by
  rw [fn, fn, fn, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

theorem fn_symm (f : I → ℝ) : (b.fn f)ᵀ = b.fn f := by
  simp only [fn, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

theorem fn_mul (f g : I → ℝ) : b.fn f * b.fn g = b.fn fun i => f i * g i := by
  unfold fn
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc b.Uᵀ, ← Matrix.mul_assoc b.Uᵀ,
    b.left, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc b.U (diagonal f),
    diagonal_mul_diagonal]

theorem fn_trace (f : I → ℝ) : (b.fn f).trace = ∑ i, f i := by
  rw [fn, trace_mul_cycle, b.left, Matrix.one_mul, trace_diagonal]

theorem fn_f2 (f : I → ℝ) : f2 (b.fn f) = ∑ i, f i ^ 2 := by
  rw [f2, fn_symm, fn_mul, fn_trace]
  simp only [sq]

theorem fn_quad (x : I → ℝ) (f : I → ℝ) :
    x ⬝ᵥ b.fn f *ᵥ x = ∑ i, f i * (b.Uᵀ *ᵥ x) i ^ 2 := by
  rw [fn, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

theorem unit_vec (x : I → ℝ) : v2 (b.Uᵀ *ᵥ x) = v2 x := by
  rw [v2_mulVec, transpose_transpose, b.right, one_mulVec]; rfl

theorem f2_right (M : Matrix I I ℝ) : f2 (M * b.U) = f2 M := by
  rw [f2, transpose_mul, ← Matrix.mul_assoc, trace_mul_cycle]
  simp only [← Matrix.mul_assoc, b.right, Matrix.one_mul, f2]

theorem sum_e : f2 A = ∑ i, b.e i ^ 2 := by
  simpa only [b.fn_self] using b.fn_f2 b.e

def mask (t : ℝ) (i : I) : ℝ := if b.e i ≤ t then 1 else 0
def low (t : ℝ) : Matrix I I ℝ := b.fn (b.mask t)

theorem low_symm (t : ℝ) : (b.low t)ᵀ = b.low t := b.fn_symm _

theorem low_idem (t : ℝ) : b.low t * b.low t = b.low t := by
  rw [low, fn_mul]
  congr 1
  funext i
  unfold mask
  split <;> simp

theorem low_gram (t : ℝ) :
    (b.low t)ᵀ * A * b.low t = b.fn fun i => if b.e i ≤ t then b.e i else 0 := by
  rw [b.low_symm]
  conv_lhs => arg 1; arg 2; rw [← b.fn_self]
  rw [low, fn_mul, fn_mul]
  congr 1
  funext i
  unfold mask
  split <;> simp

theorem high_gram (t : ℝ) :
    (1-b.low t)ᵀ * A * (1-b.low t) = b.fn fun i => if b.e i ≤ t then 0 else b.e i := by
  have hc : 1 - b.low t = b.fn (fun i => 1-b.mask t i) := by
    rw [low, ← b.fn_one, fn_sub]
  conv_lhs => arg 1; arg 2; rw [← b.fn_self]
  rw [hc, fn_symm, fn_mul, fn_mul]
  congr 1
  funext i
  unfold mask
  split <;> simp

end BasisData

namespace BasisData
variable [Fintype I] [DecidableEq I] [Fintype Ω]
variable {X : Matrix Ω I ℝ} (b : BasisData (Xᵀ*X))

omit [DecidableEq I] in
theorem masked (M : Matrix I I ℝ) :
    (X*M)ᵀ * (X*M) = Mᵀ * (Xᵀ*X) * M := by
  simp only [Matrix.mul_assoc, transpose_mul]

theorem low_bound (t : ℝ) (ht : 0 ≤ t) : Bound (X * b.low t) t := by
  intro x
  rw [v2_mulVec, masked, b.low_gram, b.fn_quad]
  conv_rhs => rw [← b.unit_vec x, v2_eq, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  split
  · assumption
  · exact ht

/-- Tail on the B side with cutoff 1/s. -/
theorem high_trace {s : ℝ} (hs : 0 < s) :
    f2 (X*(1-b.low (1/s))) ≤ s * f2 (Xᵀ*X) := by
  rw [f2, masked, b.high_gram, b.fn_trace, b.sum_e, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · exact mul_nonneg hs.le (sq_nonneg _)
  · rename_i h
    have hh := lt_of_not_ge h
    have he := (div_lt_iff₀ hs).mp hh
    have h0 := (one_div_pos.mpr hs).trans hh
    linarith only [mul_le_mul_of_nonneg_left he.le h0.le]

/-- The high A eigenspace is controlled by the off-diagonal entries in
the original coordinates. There is no dependence on the dimension. -/
theorem high_f2 {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ i, (Xᵀ*X) i i ≤ 1) :
    f2 ((X*(1-b.low (1+ρ)))ᵀ * (X*(1-b.low (1+ρ)))) ≤
      (1+1/ρ)^2 * f2 (off (Xᵀ*X)) := by
  let A := Xᵀ*X
  let g := fun i => if b.e i ≤ 1+ρ then 0 else b.e i
  have left : f2 (b.U * diagonal g) = f2 (b.fn g) := by
    rw [fn_f2, f2, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc b.Uᵀ,
      b.left, Matrix.one_mul, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
    simp only [sq]
  have he (i j : I) : (off A * b.U) i j = b.U i j * (b.e j - A i i) := by
    unfold off A
    rw [Matrix.sub_mul, b.eigen, Matrix.sub_apply, mul_diagonal, diagonal_mul, diag_apply]
    ring
  rw [masked, b.high_gram, ← left, ← b.f2_right (off A), f2_eq, f2_eq, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_diagonal, he, ← mul_pow]
  unfold g
  split
  · rw [mul_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  · rename_i h
    have hj := lt_of_not_ge h
    have h1 : 1 ≤ (b.e j - A i i)/ρ := (le_div_iff₀ hρ).mpr (by
      have hi : A i i ≤ 1 := hd i
      linarith only [hi,hj])
    have h2 : b.e j ≤ (1+1/ρ) * (b.e j - A i i) := by
      have hi : A i i ≤ 1 := hd i
      rw [add_mul, one_mul, one_div, inv_mul_eq_div]
      linarith only [hi,h1]
    rw [mul_left_comm (1+1/ρ), mul_pow (b.U i j), mul_pow (b.U i j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h2 2) (sq_nonneg _)
end BasisData

section projections
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ}
  (ps : Pᵀ = P) (pi : P*P = P) (qs : Qᵀ = Q) (qi : Q*Q = Q)

include ps pi in
omit [DecidableEq J] in
private theorem split_left (L : Matrix I J ℝ) :
    f2 ((1-P)*L) + f2 (P*L) = f2 L := by
  have he : (Lᵀ * (P*L)).trace = f2 (P*L) := by
    rw [f2, transpose_mul, ps, Matrix.mul_assoc, ← Matrix.mul_assoc P, pi]
  rw [Matrix.sub_mul, Matrix.one_mul, f2_sub, he]
  ring

include ps pi qs qi in
private theorem split_both (L : Matrix I J ℝ) :
    f2 ((1-P)*L) + f2 (P*L*(1-Q)) + f2 (P*L*Q) = f2 L := by
  have h := split_left qs qi (P*L)ᵀ
  have hh : ∀ R : Matrix J J ℝ, Rᵀ = R → f2 (R*(P*L)ᵀ) = f2 (P*L*R) := by
    intro R hR
    rw [← f2_trans, transpose_mul, transpose_transpose, hR]
  rw [hh (1-Q) (by rw [transpose_sub, transpose_one, qs]), hh Q qs, f2_trans] at h
  rw [add_assoc, h, split_left ps pi]

include ps pi qs qi in
omit [DecidableEq I] [DecidableEq J] in
private theorem cross_trace (L : Matrix I J ℝ) :
    ((P*L*Q)ᵀ * L).trace = f2 (P*L*Q) := by
  have h : (P*L*Q)ᵀ * P = (P*L*Q)ᵀ := by
    simp only [transpose_mul, ps, Matrix.mul_assoc, pi]
  have g : Q * (P*L*Q)ᵀ = (P*L*Q)ᵀ := by
    rw [transpose_mul, qs, ← Matrix.mul_assoc, qi]
  rw [f2, ← Matrix.mul_assoc, trace_mul_cycle, g, ← Matrix.mul_assoc, h]

end projections

section estimate
variable [Fintype Ω] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (X : Matrix Ω I ℝ) (Y : Matrix Ω J ℝ)

/-- The coefficients for a fixed record, with s = sqrt(gamma).
X and Y are centered and weighted for the same conditional law. -/
def coeff (ρ s : ℝ) : Matrix I J ℝ :=
  (BasisData.gram X).low (1+ρ) * (Xᵀ*Y) * (BasisData.gram Y).low (1/s)

private theorem split_coeff (ρ s : ℝ) :
    f2 ((X*(1-(BasisData.gram X).low (1+ρ)))ᵀ * Y) +
    f2 ((X*(BasisData.gram X).low (1+ρ))ᵀ * (Y*(1-(BasisData.gram Y).low (1/s)))) +
    f2 (coeff X Y ρ s) = f2 (Xᵀ*Y) := by
  let b := BasisData.gram X
  let d := BasisData.gram Y
  have h := split_both (b.low_symm (1+ρ)) (b.low_idem (1+ρ)) (d.low_symm (1/s))
    (d.low_idem (1/s)) (Xᵀ*Y)
  simp only [coeff, transpose_mul, transpose_sub, transpose_one, BasisData.low_symm,
    Matrix.mul_assoc, b, d] at h ⊢
  exact h

theorem coeff_bound {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    Bound (coeff X Y ρ s)ᵀ ((1+ρ)/s) := by
  let P := (BasisData.gram X).low (1+ρ)
  let Q := (BasisData.gram Y).low (1/s)
  have hp := (BasisData.gram X).low_bound (1+ρ) (by positivity)
  have hq := (BasisData.gram Y).low_bound (1/s) (by positivity)
  have he : coeff X Y ρ s = (X*P)ᵀ * (Y*Q) := by
    simp only [P, Q, coeff, transpose_mul, BasisData.low_symm, Matrix.mul_assoc]
  rw [he, ← mul_one_div]
  exact ((hp.transp (by positivity)).mul hq (by positivity)).transp (by positivity)

/-- Total loss of squared Frobenius norm. -/
theorem coeff_loss {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hd : ∀ i, (Xᵀ*X) i i ≤ 1) :
    f2 (Xᵀ*Y) - f2 (coeff X Y ρ s) ≤
      (1+1/ρ) * √(f2 (off (Xᵀ*X))) * √(f2 (Yᵀ*Y)) +
      (1+ρ) * s * f2 (Yᵀ*Y) := by
  let b := BasisData.gram X
  let d := BasisData.gram Y
  let P := b.low (1+ρ)
  let Q := d.low (1/s)
  have hl : f2 ((X*(1-P))ᵀ * Y) ≤
      (1+1/ρ) * √(f2 (off (Xᵀ*X))) * √(f2 (Yᵀ*Y)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (f2_nn _), Real.sq_sqrt (f2_nn _)]
    exact (gram_cross (X*(1-P)) Y).trans
      (mul_le_mul_of_nonneg_right (b.high_f2 hρ hd) (f2_nn _))
  have hr : f2 ((X*P)ᵀ * (Y*(1-Q))) ≤ (1+ρ) * s * f2 (Yᵀ*Y) := by
    rw [_root_.mul_assoc]
    exact (((b.low_bound (1+ρ) (by positivity)).transp (by positivity)).f2_mul _).trans
      (mul_le_mul_of_nonneg_left (d.high_trace hs) (by positivity))
  rw [← split_coeff X Y ρ s, add_sub_cancel_right]
  exact add_le_add hl hr

/-- Cost against any target Y0 with XᵀY0 = XᵀY. For a truly centered
predictor and uncentered target this equality is proved below. -/
theorem coeff_cost {ρ s : ℝ} (hρ : 0 < ρ)
    (Y0 : Matrix Ω J ℝ) (h0 : Xᵀ*Y0 = Xᵀ*Y) :
    f2 (X * coeff X Y ρ s - Y0) ≤ f2 Y0 - (1-ρ)*f2 (coeff X Y ρ s) := by
  let b := BasisData.gram X
  let d := BasisData.gram Y
  let P := b.low (1+ρ)
  let Q := d.low (1/s)
  let C := coeff X Y ρ s
  have he : (X*P)*C = X*C := by
    rw [Matrix.mul_assoc]
    have hp : P*C = C := by
      change P*(P*(Xᵀ*Y)*Q) = P*(Xᵀ*Y)*Q
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, b.low_idem (1+ρ)]
    rw [hp]
  have hb : f2 (X*C) ≤ (1+ρ)*f2 C := by
    have h := (b.low_bound (1+ρ) (by positivity)).f2_mul C
    rw [he] at h
    exact h
  have hc : ((X*C)ᵀ * Y0).trace = f2 C := by
    rw [transpose_mul, Matrix.mul_assoc, h0]
    exact cross_trace (b.low_symm _) (b.low_idem _) (d.low_symm _) (d.low_idem _) (Xᵀ*Y)
  change f2 (X*C - Y0) ≤ f2 Y0 - (1-ρ)*f2 C
  rw [f2_sub, hc]
  linarith only [hb]
end estimate


/-! ## Conditional laws and the original sign coordinates -/

/-- A finite probability vector. Zero masses are allowed. -/
structure Law (Ω : Type*) [Fintype Ω] where
  wt : Ω → ℝ
  nonneg : ∀ w, 0 ≤ wt w
  mass : ∑ w, wt w = 1

namespace Law
variable [Fintype Ω] (μ : Law Ω)

def avg (f : Ω → ℝ) := ∑ w, μ.wt w * f w

theorem avg_const (r : ℝ) : μ.avg (fun _ => r) = r := by
  rw [avg, ← sum_mul, μ.mass, one_mul]
theorem avg_add (f g : Ω → ℝ) :
    μ.avg (fun w => f w + g w) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]
theorem avg_sub (f g : Ω → ℝ) :
    μ.avg (fun w => f w - g w) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]
theorem avg_mul (a : ℝ) (f : Ω → ℝ) :
    μ.avg (fun w => a * f w) = a * μ.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..
theorem avg_mul_right (a : ℝ) (f : Ω → ℝ) :
    μ.avg (fun w => f w * a) = μ.avg f * a := by
  simp only [avg, sum_mul, _root_.mul_assoc]
theorem avg_le {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (μ.nonneg _)
theorem avg_nn {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ μ.avg f :=
  sum_nonneg fun w _ => mul_nonneg (μ.nonneg w) (h w)

theorem cs_sqrt (f g : Ω → ℝ) (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w) :
    μ.avg (fun w => √(f w) * √(g w)) ^ 2 ≤ μ.avg f * μ.avg g := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun w => √(μ.wt w) * √(f w))
    (fun w => √(μ.wt w) * √(g w))
  have ht (w : Ω) :
      √(μ.wt w) * √(f w) * (√(μ.wt w) * √(g w)) = μ.wt w * (√(f w) * √(g w)) := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (μ.nonneg _)]
  simpa only [ht, mul_pow, Real.sq_sqrt (μ.nonneg _), Real.sq_sqrt (hf _),
    Real.sq_sqrt (hg _), avg] using h

def centered (f : Ω → ℝ) (w : Ω) := f w - μ.avg f

theorem centered_avg (f : Ω → ℝ) : μ.avg (μ.centered f) = 0 := by
  unfold centered
  rw [avg_sub, avg_const, sub_self]

theorem cross_center (f g : Ω → ℝ) :
    μ.avg (fun w => μ.centered f w * g w) =
    μ.avg (fun w => μ.centered f w * μ.centered g w) := by
  have h (w : Ω) : μ.centered f w * μ.centered g w =
      μ.centered f w * g w - μ.centered f w * μ.avg g := mul_sub ..
  simp only [h, avg_sub, avg_mul_right, centered_avg, zero_mul, sub_zero]

theorem variance_bound (f : Ω → ℝ) (h : ∀ w, f w = 1 ∨ f w = -1) :
    μ.avg (fun w => μ.centered f w * μ.centered f w) ≤ 1 := by
  rw [← cross_center]
  have he (w : Ω) : μ.centered f w * f w = 1 - μ.avg f * f w := by
    unfold centered
    rcases h w with hv | hv <;> rw [hv] <;> ring
  simp only [he, avg_sub, avg_const, avg_mul]
  linarith only [sq_nonneg (μ.avg f)]

/-- Weighted data matrix. Variables are columns and samples are rows. -/
def wtMat (x : I → Ω → ℝ) : Matrix Ω I ℝ := Matrix.of fun w i => √(μ.wt w) * x i w

theorem gram_entry (x : I → Ω → ℝ) (y : J → Ω → ℝ) (i : I) (j : J) :
    ((μ.wtMat x)ᵀ * μ.wtMat y) i j = μ.avg (fun w => x i w * y j w) := by
  simp only [Matrix.mul_apply, transpose_apply, wtMat, Matrix.of_apply, avg]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (μ.nonneg _)]

theorem f2_sign [Fintype I] (x : I → Ω → ℝ) (h : ∀ i w, x i w = 1 ∨ x i w = -1) :
    f2 (μ.wtMat x) = (Fintype.card I : ℝ) := by
  have he (i : I) (w : Ω) : x i w * x i w = 1 := by
    rcases h i w with hv | hv <;> rw [hv] <;> norm_num
  simp only [f2, trace, diag_apply, gram_entry, he, avg_const, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
end Law

/-- The conditional data at a record z. I and J index unread coordinates.
No independence or unbiasedness is required. -/
structure Slice (Ω I J : Type*) [Fintype Ω] where
  μ : Law Ω
  original : Ω → I → ℝ
  Y : J → Ω → ℝ
  hx : ∀ w i, original w i = 1 ∨ original w i = -1
  hy : ∀ j w, Y j w = 1 ∨ Y j w = -1

namespace Slice
variable [Fintype Ω] (p : Slice Ω I J)

def a (i : I) := p.μ.avg fun w => p.original w i

def Xc : Matrix Ω I ℝ := p.μ.wtMat (fun i => p.μ.centered (fun w => p.original w i))
def Yc : Matrix Ω J ℝ := p.μ.wtMat (fun j => p.μ.centered (p.Y j))

def A := p.Xcᵀ * p.Xc
def B := p.Ycᵀ * p.Yc
def L := p.Xcᵀ * p.Yc

theorem A_entry (i k : I) : p.A i k = p.μ.avg
    (fun w => (p.original w i - p.a i) * (p.original w k - p.a k)) := p.μ.gram_entry _ _ _ _
theorem B_entry (j k : J) : p.B j k = p.μ.avg
    (fun w => (p.Y j w - p.μ.avg (p.Y j)) * (p.Y k w - p.μ.avg (p.Y k))) :=
  p.μ.gram_entry _ _ _ _
theorem L_entry (i : I) (j : J) : p.L i j = p.μ.avg
    (fun w => (p.original w i - p.a i) * (p.Y j w - p.μ.avg (p.Y j))) :=
  p.μ.gram_entry _ _ _ _

theorem A_diag (i : I) : p.A i i ≤ 1 := by
  rw [A, Xc, Law.gram_entry]
  exact p.μ.variance_bound _ (fun w => p.hx w i)

theorem B_diag (j : J) : p.B j j ≤ 1 := by
  rw [B, Yc, Law.gram_entry]
  exact p.μ.variance_bound _ (p.hy j)

theorem X_Yraw : p.Xcᵀ * p.μ.wtMat p.Y = p.L := by
  ext i j
  rw [L, Xc, Yc, Law.gram_entry, Law.gram_entry]
  exact p.μ.cross_center _ _

variable [Fintype I] [Fintype J]

def OpBound (c : J → I → ℝ) (K : ℝ) : Prop :=
  ∀ x : I → ℝ, ∑ j, (∑ i, c j i * x i)^2 ≤ K * ∑ i, x i^2

def centeredCost (c : J → I → ℝ) : ℝ :=
  p.μ.avg fun w => ∑ j, ((∑ i, c j i * (p.original w i - p.a i)) - p.Y j w)^2

theorem center_eq (C : Matrix I J ℝ) :
    p.centeredCost (fun j i => C i j) = f2 (p.Xc*C - p.μ.wtMat p.Y) := by
  rw [centeredCost, Law.avg, f2_eq]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (p.Xc*C - p.μ.wtMat p.Y) w j =
      √(p.μ.wt w) * ((∑ i, C i j * (p.original w i - p.a i)) - p.Y j w) := by
    rw [Matrix.sub_apply, Matrix.mul_apply, mul_sub, mul_sum]
    simp only [Xc, Law.wtMat, Matrix.of_apply, Law.centered, a]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [he, mul_pow, Real.sq_sqrt (p.μ.nonneg _)]

variable [DecidableEq I] [DecidableEq J]

omit [Fintype I] [DecidableEq I] in
theorem B_size {N : ℝ} (hn : (Fintype.card J : ℝ) ≤ N) :
    f2 p.B ≤ N + f2 (off p.B) := by
  have h : ∑ j, p.B j j ^ 2 ≤ ∑ _j : J, (1:ℝ) := by
    refine sum_le_sum fun j _ => ?_
    have h0 : 0 ≤ p.B j j := by
      rw [B_entry]; exact p.μ.avg_nn fun _ => mul_self_nonneg _
    exact (pow_le_pow_left₀ h0 (p.B_diag j) 2).trans (by norm_num)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [f2_off p.B]
  linarith only [h, hn]

def c (ρ s : ℝ) (j : J) (i : I) := coeff p.Xc p.Yc ρ s i j
def gain (ρ s : ℝ) := f2 (coeff p.Xc p.Yc ρ s)

theorem op {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) : OpBound (p.c ρ s) ((1+ρ)/s) := by
  intro x
  have h := coeff_bound p.Xc p.Yc hρ hs x
  simp only [v2_eq, mulVec_apply, row, dotProduct, transpose_apply, c] at h ⊢
  exact h

theorem gain_loss {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    f2 p.L - p.gain ρ s ≤ (1+1/ρ)*√(f2 (off p.A))*√(f2 p.B) + (1+ρ)*s*f2 p.B :=
  coeff_loss p.Xc p.Yc hρ hs p.A_diag

theorem cost {N ρ s : ℝ} (hρ : 0 < ρ) (hn : (Fintype.card J : ℝ) ≤ N) :
    p.centeredCost (p.c ρ s) ≤ N - (1-ρ)*p.gain ρ s := by
  have h := coeff_cost p.Xc p.Yc (s := s) hρ (p.μ.wtMat p.Y) p.X_Yraw
  rw [p.μ.f2_sign p.Y p.hy] at h
  unfold c
  rw [center_eq]
  exact h.trans (sub_le_sub hn le_rfl)
end Slice

/-- The loss budget in Q8.2. -/
def D₀ (ρ γ U_A U_B E_L : ℝ) : ℝ :=
  E_L + (1+1/ρ)*√(U_A*(1+U_B)) + (1+ρ)*√γ*(1+U_B)

/-- From the three averaged inequalities (20) to the retained energy, operator
bound and centered cost for the *same* coefficient matrix on each record.
The sample space and both index types may depend on z. -/
theorem conditional {Z : Type*} [Fintype Z]
    {O I J : Z → Type*} [∀ z, Fintype (O z)]
    [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)]
    [∀ z, Fintype (J z)] [∀ z, DecidableEq (J z)]
    (ν : Law Z) (p : ∀ z, Slice (O z) (I z) (J z))
    {N ρ γ U_A U_B E_L : ℝ} (hn : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ : 0 < γ)
    (hEL : 0 ≤ E_L) (hsize : ∀ z, (Fintype.card (J z) : ℝ) ≤ N)
    (hA : ν.avg (fun z => f2 (off (p z).A)) ≤ U_A*N)
    (hB : ν.avg (fun z => f2 (off (p z).B)) ≤ U_B*N)
    (hL : N*(1-E_L) ≤ ν.avg (fun z => f2 (p z).L)) :
    (∀ z, Slice.OpBound ((p z).c ρ √γ) ((1+ρ)/√γ)) ∧
    N*(1-D₀ ρ γ U_A U_B E_L) ≤ ν.avg (fun z => (p z).gain ρ √γ) ∧
    ν.avg (fun z => (p z).centeredCost ((p z).c ρ √γ)) ≤ (D₀ ρ γ U_A U_B E_L+ρ)*N := by
  have hs := Real.sqrt_pos.mpr hγ
  have ha : 0 ≤ U_A := nonneg_of_mul_nonneg_left
    ((ν.avg_nn (fun z => f2_nn (off (p z).A))).trans hA) hn
  have hb : 0 ≤ U_B := nonneg_of_mul_nonneg_left
    ((ν.avg_nn (fun z => f2_nn (off (p z).B))).trans hB) hn
  have hbt : ν.avg (fun z => f2 (p z).B) ≤ (1+U_B)*N := by
    have ht := ν.avg_le fun z => (p z).B_size (hsize z)
    rw [ν.avg_add, ν.avg_const] at ht
    linarith only [ht, hB]
  have hcs : ν.avg (fun z => √(f2 (off (p z).A))*√(f2 (p z).B)) ≤
      √(U_A*(1+U_B))*N := by
    apply le_of_sq_le_sq _ (by positivity)
    have hc := ν.cs_sqrt (fun z => f2 (off (p z).A)) (fun z => f2 (p z).B)
      (fun _ => f2_nn _) (fun _ => f2_nn _)
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ U_A*(1+U_B))]
    have he : U_A*(1+U_B)*N^2 = U_A*N*((1+U_B)*N) := by ring
    rw [he]
    exact hc.trans (mul_le_mul hA hbt (ν.avg_nn fun _ => f2_nn _) (by positivity))
  have gain : N*(1-D₀ ρ γ U_A U_B E_L) ≤ ν.avg (fun z => (p z).gain ρ √γ) := by
    have ht := ν.avg_le fun z => (p z).gain_loss hρ hs
    simp only [ν.avg_sub, ν.avg_add, _root_.mul_assoc (1+1/ρ), ν.avg_mul] at ht
    unfold D₀
    linarith only [ht, hL, mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 1+1/ρ),
      mul_le_mul_of_nonneg_left hbt (by positivity : 0 ≤ (1+ρ)*√γ)]
  refine ⟨fun z => (p z).op hρ hs, gain, ?_⟩
  have hc := ν.avg_le fun z => (p z).cost (s := √γ) hρ (hsize z)
  rw [ν.avg_sub, ν.avg_const, ν.avg_mul] at hc
  have hd : 0 ≤ D₀ ρ γ U_A U_B E_L := by unfold D₀; positivity
  linarith only [hc, mul_le_mul_of_nonneg_left gain (sub_nonneg.mpr hρ1),
    mul_nonneg (mul_nonneg hρ.le hd) hn.le]

#print axioms gram_cross
#print axioms coeff_bound
#print axioms coeff_loss
#print axioms coeff_cost
#print axioms conditional

end QGapSpectrum

