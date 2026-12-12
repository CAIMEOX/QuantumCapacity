import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators Matrix
open Finset
noncomputable section
namespace QGapHash

/-
Q6. Estimate (12) for a uniform binary linear hash and a tensor of weak signals.

All spaces, sums and averages are finite, including the random matrix ensemble.
The blocks are real symmetric. We use the trace norm for Hermitian matrices,
the sum of absolute eigenvalues. The physical application has |γ| ≤ 1.
The matrix inequality also holds outside that range.
-/
abbrev Bit := ZMod 2
abbrev Bits (I : Type*) := I → Bit
/-- The matrix is stored by columns. -/
abbrev Code (I J : Type*) := I → Bits J

section Hash

variable {I J : Type*} [Fintype I]

def applyCode (M : Code I J) (x : Bits I) : Bits J := ∑ i, x i • M i

lemma applyCode_add (M : Code I J) (x y : Bits I) :
    applyCode M (x + y) = applyCode M x + applyCode M y := by
  simp [applyCode, add_smul, sum_add_distrib]

lemma applyCode_smul (M : Code I J) (c : Bit) (x : Bits I) :
    applyCode M (c • x) = c • applyCode M x := by
  simp [applyCode, mul_smul, smul_sum]

lemma cards (I : Type*) [Fintype I] [DecidableEq I] :
    (Fintype.card (Bits I) : ℝ) = 2 ^ Fintype.card I := by
  simp [Bits, Bit, ZMod.card]

def mass (X : Type*) [Fintype X] : ℝ := (Fintype.card X : ℝ)⁻¹

lemma mass_card (X : Type*) [Fintype X] [Nonempty X] :
    (Fintype.card X : ℝ) * mass X = 1 := by
  unfold mass
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma mass_nonneg (X : Type*) [Fintype X] : 0 ≤ mass X := by
  unfold mass
  positivity

def hit {X : Type*} [DecidableEq X] (x y : X) : ℝ := if x = y then 1 else 0

lemma sum_hit {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    ∑ y, hit x y = 1 := by simp [hit]

lemma bit_diff (x y : Bit) (h : x ≠ y) : x - y = 1 := by
  exact (by decide : ∀ x y : Bit, x ≠ y → x - y = 1) x y h

variable [DecidableEq I]

lemma translate (M : Code I J) (x : Bits I) (i : I) (t : Bits J) :
    applyCode (M + Pi.single i t) x = applyCode M x + x i • t := by
  simp only [applyCode, Pi.add_apply, smul_add, sum_add_distrib]
  simp [Pi.single_apply, smul_ite]

/-- The difference of the outputs on distinct words is uniform.
The individual output on the zero word need not be uniform. -/
theorem collision (J : Type*) [Fintype J] [DecidableEq J] (x y : Bits I) (hne : x ≠ y) :
    (𝔼 M : Code I J, hit (applyCode M x) (applyCode M y)) = mass (Bits J) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let f (M : Code I J) := applyCode M x - applyCode M y
  have h (t : Bits J) :
      (𝔼 M : Code I J, hit (applyCode M x) (applyCode M y)) = 𝔼 M, hit (f M) t := by
    refine Fintype.expect_equiv (Equiv.addRight ((Pi.single i t) : Code I J)) _ _ ?_
    intro M
    simp only [Equiv.coe_addRight, f]
    rw [translate, translate, add_sub_add_comm, ← sub_smul, bit_diff _ _ hi, one_smul]
    simp [hit, sub_eq_zero]
  have hs := congrArg (fun g : Bits J → ℝ => ∑ t, g t) (funext h)
  rw [sum_const, card_univ, nsmul_eq_mul, ← expect_sum_comm] at hs
  simp only [sum_hit, Fintype.expect_const] at hs
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (hs.trans (mass_card _).symm)

variable [Fintype J] [DecidableEq J]

def weight (M : Code I J) (z : Bits J) (x : Bits I) : ℝ :=
  hit (applyCode M x) z - mass (Bits J)

lemma hit_product {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (x y : X) :
    ∑ z, (hit x z - mass X) * (hit y z - mass X) = hit x y - mass X := by
  have he : ∑ z, hit x z * hit y z = hit x y := by
    simp [hit]
  simp only [sub_mul, mul_sub, sum_sub_distrib, he, ← sum_mul, ← mul_sum, sum_hit]
  rw [sum_const, card_univ, nsmul_eq_mul, mass_card]
  ring

lemma weight_cov (J : Type*) [Fintype J] [DecidableEq J] (x y : Bits I) :
    (𝔼 M : Code I J, ∑ z, weight M z x * weight M z y) =
      if x = y then 1 - mass (Bits J) else 0 := by
  simp only [weight, hit_product, expect_sub_distrib, Fintype.expect_const]
  by_cases he : x = y
  · subst y
    simp [hit]
  · rw [collision _ x y he, ite_eq_right he, sub_self]

lemma scalar_square {X : Type*} [Fintype X] (w r : X → ℝ) :
    (𝔼 x, w x * r x) ^ 2 = 𝔼 x, 𝔼 y, w x * w y * (r x * r y) := by
  rw [sq, expect_mul]
  apply expect_congr rfl
  intro x _
  rw [mul_expect]
  apply expect_congr rfl
  intro y _
  ring

lemma scalar_energy (J : Type*) [Fintype J] [DecidableEq J] (r : Bits I → ℝ) :
    (𝔼 M : Code I J, ∑ z, (𝔼 x, weight M z x * r x)^2)
      = (1 - mass (Bits J)) * mass (Bits I) * 𝔼 x, r x ^ 2 := by
  simp_rw [scalar_square, ← expect_sum_comm, ← sum_mul]
  rw [expect_comm]
  rw [mul_expect]
  apply expect_congr rfl
  intro x _
  rw [expect_comm]
  simp_rw [← expect_mul, weight_cov J]
  rw [Fintype.expect_eq_sum_div_card]
  simp [ite_mul, mass]
  ring

end Hash

section Trace

variable {K : Type*} [Fintype K] [DecidableEq K] {A : Matrix K K ℝ}

def traceNorm (h : A.IsHermitian) : ℝ := ∑ i, |h.eigenvalues i|

private def phase (x : ℝ) := if 0 ≤ x then (1 : ℝ) else -1

private lemma phase_mul (x : ℝ) : phase x * x = |x| := by
  unfold phase
  split
  · simpa using (abs_of_nonneg ‹0 ≤ x›).symm
  · simpa using (abs_of_neg (not_le.mp ‹¬0 ≤ x›)).symm

private lemma phase_sq (x : ℝ) : phase x * phase x = 1 := by
  unfold phase
  split <;> simp

lemma trace_test (h : A.IsHermitian) :
    ∃ Q : Matrix K K ℝ, star Q = Q ∧ Q * Q = 1 ∧ (Q * A).trace = traceNorm h := by
  let d : K → ℝ := fun i => phase (h.eigenvalues i)
  let D := Matrix.diagonal d
  let φ := Unitary.conjStarAlgAut ℝ (Matrix K K ℝ) h.eigenvectorUnitary
  refine ⟨φ D, ?_, ?_, ?_⟩
  · rw [← map_star]
    simp [D, Matrix.star_eq_conjTranspose]
  · rw [← map_mul]
    have : D * D = 1 := by
      unfold D d
      simp only [Matrix.diagonal_mul_diagonal, phase_sq, Matrix.diagonal_one]
    rw [this, map_one]
  · have ha : A = φ (Matrix.diagonal h.eigenvalues) := by
      simpa [RCLike.ofReal_real_eq_id, φ] using h.spectral_theorem
    have htr (M : Matrix K K ℝ) : (φ M).trace = M.trace := by
      unfold φ
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
        Unitary.coe_star_mul_self, one_mul]
    conv_lhs => rw [ha, ← map_mul, htr]
    simp [D, d, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, phase_mul, traceNorm]

lemma trace_rows (Q : Matrix K K ℝ) (hs : star Q = Q) (ho : Q * Q = 1) (i : K) :
    ∑ j, Q i j ^ 2 = 1 := by
  have ht (j : K) : Q j i = Q i j := by
    simpa [Matrix.star_eq_conjTranspose] using congrArg (fun A : Matrix K K ℝ => A i j) hs
  have hb := congrArg (fun A : Matrix K K ℝ => A i i) ho
  simpa only [Matrix.mul_apply, ht, Matrix.one_apply_eq, sq] using hb

/-- Dimension-free deweighting for a positive diagonal reference
whose entrywise square root is r. -/
theorem deweight (r : K → ℝ) (hr : ∀ i, 0 < r i) (hr2 : ∑ i, r i ^ 2 = 1)
    (h : A.IsHermitian) :
    traceNorm h ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 / (r i * r j) := by
  obtain ⟨Q, hs, ho, htrace⟩ := trace_test h
  let w i j := Q i j ^ 2 * (r i * r j)
  let g i j := A i j ^ 2 / (r i * r j)
  have hw (i j : K) : 0 ≤ w i j := mul_nonneg (sq_nonneg _) (mul_pos (hr i) (hr j)).le
  have hg (i j : K) : 0 ≤ g i j := div_nonneg (sq_nonneg _) (mul_pos (hr i) (hr j)).le
  have hsym (i j : K) : Q j i = Q i j := by
    simpa [Matrix.star_eq_conjTranspose] using congrArg (fun A : Matrix K K ℝ => A i j) hs
  have hsymA (i j : K) : A j i = A i j := by simpa using h.apply i j
  have hw2 : (∑ i, ∑ j, w i j) ≤ 1 := by
    have hrow : (∑ i, ∑ j, Q i j ^ 2 * r i ^ 2) = 1 := by
      simp only [← sum_mul, trace_rows Q hs ho, one_mul, hr2]
    have hcol : (∑ i, ∑ j, Q i j ^ 2 * r j ^ 2) = 1 := by
      rw [sum_comm, ← hrow]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsym i j]
    have hh : (∑ i, ∑ j, (w i j + w i j)) ≤
        ∑ i, ∑ j, (Q i j ^ 2 * r i ^ 2 + Q i j ^ 2 * r j ^ 2) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      unfold w
      nlinarith only [mul_nonneg (sq_nonneg (Q i j)) (sq_nonneg (r i - r j))]
    simp only [sum_add_distrib, hrow, hcol] at hh
    linarith
  have hterm (i j : K) : (Q i j * A j i)^2 ≤ w i j * g i j := by
    rw [hsymA i j, mul_pow]
    unfold w g
    rw [mul_assoc, mul_div_cancel₀ _ (mul_pos (hr i) (hr j)).ne']
  have hcs : (∑ i, ∑ j, Q i j * A j i)^2 ≤ (∑ i, ∑ j, w i j) * ∑ i, ∑ j, g i j :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun i _ => sum_nonneg fun j _ => hw i j)
      (fun i _ => sum_nonneg fun j _ => hg i j)
      (fun i _ => sum_sq_le_sum_mul_sum_of_sq_le_mul univ
        (fun j _ => hw i j) (fun j _ => hg i j) (fun j _ => hterm i j))
  rw [← htrace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact hcs.trans (mul_le_of_le_one_left (sum_nonneg fun i _ =>
    sum_nonneg fun j _ => hg i j) hw2)

end Trace

section Signal

def prob (u : ℝ) (p : Bit) : ℝ := if p = 0 then 1-u else u

def polarity (x : Bit) : ℝ := if x = 0 then 1 else -1

/-- The weak-signal density matrix, in the computational basis. -/
def rho (u γ : ℝ) (x p q : Bit) : ℝ :=
  if p = q then prob u p else γ * polarity x * Real.sqrt (u * (1-u))

def b0 (u γ : ℝ) := 1 + 2 * γ^2 * Real.sqrt (u * (1-u))

lemma sum_bits (f : Bit → ℝ) : ∑ i, f i = f 0 + f 1 := by
  exact Fin.sum_univ_two f

lemma rho_symm (u γ : ℝ) (x p q : Bit) : rho u γ x q p = rho u γ x p q := by
  by_cases h : p = q
  · subst q; rfl
  simp [rho, h, Ne.symm h]

lemma prob_pos {u : ℝ} (hu : 0 < u) (hu' : u < 1) (p : Bit) : 0 < prob u p := by
  unfold prob
  split <;> linarith

lemma prob_sum (u : ℝ) : ∑ p, prob u p = 1 := by
  rw [sum_bits]
  simp [prob]

lemma rho_sum (u γ : ℝ) (p q : Bit) :
    ∑ x, rho u γ x p q = 2 * (if p = q then prob u p else 0) := by
  rw [sum_bits]
  by_cases h : p = q
  · simp [rho, h, two_mul]
  simp [rho, h, polarity]

lemma rho_energy {u : ℝ} (hu : 0 < u) (hu' : u < 1) (γ : ℝ) (x : Bit) :
    ∑ p, ∑ q, rho u γ x p q ^ 2 / (Real.sqrt (prob u p) * Real.sqrt (prob u q)) = b0 u γ := by
  have hr : 0 < 1-u := by linarith
  have h0 := Real.sqrt_pos_of_pos hu
  have h1 := Real.sqrt_pos_of_pos hr
  have h2 : polarity x ^ 2 = 1 := by unfold polarity; split <;> norm_num
  simp only [sum_bits, rho, prob, b0, Real.sqrt_mul hu.le]
  simp only [ite_true, one_ne_zero, zero_ne_one, ite_false, mul_pow, h2, mul_one]
  have h3 := Real.sq_sqrt hu.le
  have h4 := Real.sq_sqrt hr.le
  field_simp
  ring_nf
  grind

variable {I : Type*} [Fintype I]

def state (u γ : ℝ) (x : Bits I) : Matrix (Bits I) (Bits I) ℝ :=
  Matrix.of fun p q => ∏ i, rho u γ (x i) (p i) (q i)

def root (u : ℝ) (p : Bits I) : ℝ := ∏ i, Real.sqrt (prob u (p i))

lemma root_pos {u : ℝ} (hu : 0 < u) (hu' : u < 1) (p : Bits I) : 0 < root u p :=
  prod_pos fun i _ => Real.sqrt_pos_of_pos (prob_pos hu hu' (p i))

lemma state_symm (u γ : ℝ) (x p q : Bits I) : state u γ x q p = state u γ x p q := by
  apply prod_congr rfl
  exact fun i _ => rho_symm _ _ _ _ _

variable [DecidableEq I]

def thermal (I : Type*) [Fintype I] [DecidableEq I] (u : ℝ) : Matrix (Bits I) (Bits I) ℝ :=
  Matrix.diagonal fun p => ∏ i, prob u (p i)

lemma tensor_sum (f : I → Bit → ℝ) :
    (∑ p : Bits I, ∏ i, f i (p i)) = ∏ i, ∑ z, f i z := (Fintype.prod_sum f).symm

lemma root_sq {u : ℝ} (hu : 0 < u) (hu' : u < 1) (p : Bits I) :
    root u p ^ 2 = thermal I u p p := by
  simp only [root, ← prod_pow, Real.sq_sqrt (prob_pos hu hu' _).le,
    thermal, Matrix.diagonal_apply_eq]

lemma root_sum_sq (I : Type*) [Fintype I] [DecidableEq I] {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∑ p : Bits I, root u p ^ 2 = 1 := by
  simp only [root, ← prod_pow, Real.sq_sqrt (prob_pos hu hu' _).le]
  rw [tensor_sum (fun _ => prob u)]
  simp [prob_sum]

lemma state_mean (u γ : ℝ) (p q : Bits I) :
    (𝔼 x, state u γ x p q) = thermal I u p q := by
  rw [Fintype.expect_eq_sum_div_card, cards, div_eq_iff (by positivity)]
  simp only [state, Matrix.of_apply]
  rw [tensor_sum (fun i x => rho u γ x (p i) (q i))]
  simp only [rho_sum, prod_mul_distrib, prod_const, card_univ, thermal, Matrix.diagonal_apply]
  by_cases h : p = q
  · subst q
    simp [mul_comm]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h, prod_eq_zero (mem_univ i) (ite_eq_right hi)]
  ring

/-- The weighted second moment factors, with the same value on every word. -/
theorem state_energy {u : ℝ} (hu : 0 < u) (hu' : u < 1) (γ : ℝ) (x : Bits I) :
    ∑ p, ∑ q, state u γ x p q ^ 2 / (root u p * root u q) = b0 u γ ^ Fintype.card I := by
  let f (i : I) (p q : Bit) := rho u γ (x i) p q ^ 2 /
    (Real.sqrt (prob u p) * Real.sqrt (prob u q))
  have he (p q : Bits I) :
      state u γ x p q ^ 2 / (root u p * root u q) = ∏ i, f i (p i) (q i) := by
    simp only [state, Matrix.of_apply, root, f, prod_div_distrib, prod_pow, prod_mul_distrib]
  have hf (p : Bits I) := tensor_sum (fun i => f i (p i))
  simp_rw [he, hf]
  rw [tensor_sum (fun i p => ∑ q, f i p q)]
  simp [f, rho_energy hu hu']

end Signal

section Estimate

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Subnormalized output block minus uniform output times the thermal reference. -/
def delta (u γ : ℝ) (M : Code I J) (z : Bits J) : Matrix (Bits I) (Bits I) ℝ :=
  Matrix.of fun p q =>
    (𝔼 x, hit (applyCode M x) z * state u γ x p q) - mass (Bits J) * thermal I u p q

lemma centered (u γ : ℝ) (M : Code I J) (z : Bits J) (p q : Bits I) :
    delta u γ M z p q = 𝔼 x, weight M z x * state u γ x p q := by
  simp only [delta, Matrix.of_apply, weight, sub_mul, expect_sub_distrib, ← mul_expect, state_mean]

theorem delta_hermitian (u γ : ℝ) (M : Code I J) (z : Bits J) :
    (delta u γ M z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [star_trivial, centered, centered]
  exact expect_congr rfl fun x _ => by rw [state_symm u γ x i j]

/-- Squared weighted Hilbert--Schmidt norm for the diagonal thermal reference. -/
def energy (u γ : ℝ) (M : Code I J) (z : Bits J) :=
  ∑ p, ∑ q, delta u γ M z p q ^ 2 / (root u p * root u q)

def cost (u γ : ℝ) (M : Code I J) :=
  ∑ z, traceNorm (delta_hermitian u γ M z)

lemma block_bound {u : ℝ} (hu : 0 < u) (hu' : u < 1) (γ : ℝ) (M : Code I J) :
    cost u γ M ^ 2 ≤ (Fintype.card (Bits J) : ℝ) * ∑ z, energy u γ M z := by
  have he (z : Bits J) := deweight (root u) (root_pos hu hu') (root_sum_sq I hu hu')
    (delta_hermitian u γ M z)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Bits J => (1 : ℝ))
    (fun z => traceNorm (delta_hermitian u γ M z))
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => he z) (by positivity))

lemma sum_reorder {P Q Z : Type*} [Fintype P] [Fintype Q] [Fintype Z]
    (f : Z → P → Q → ℝ) :
    (∑ z, ∑ p, ∑ q, f z p q) = ∑ p, ∑ q, ∑ z, f z p q := by
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

/-- Exact mean weighted energy. The factor 1 - 2^(-a) can be discarded. -/
theorem energy_mean (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (γ : ℝ) :
    (𝔼 M : Code I J, ∑ z, energy u γ M z) =
      (1 - mass (Bits J)) * mass (Bits I) * b0 u γ ^ Fintype.card I := by
  have e (p q : Bits I) :
      (𝔼 M : Code I J, ∑ z, delta u γ M z p q ^ 2 / (root u p * root u q)) =
        (1 - mass (Bits J)) * mass (Bits I) *
          (𝔼 x, state u γ x p q ^ 2 / (root u p * root u q)) := by
    simp_rw [centered, div_eq_mul_inv, ← sum_mul, ← expect_mul]
    rw [scalar_energy J (fun x => state u γ x p q), mul_assoc _ (𝔼 x, state u γ x p q ^ 2)]
  have h (M : Code I J) := sum_reorder
    (fun z p q => delta u γ M z p q ^ 2 / (root u p * root u q))
  unfold energy
  simp_rw [h]
  rw [expect_sum_comm]
  simp_rw [expect_sum_comm univ univ
    (fun (M : Code I J) (q : Bits I) => ∑ z, delta u γ M z _ q ^ 2 / (root u _ * root u q))]
  simp_rw [e, ← mul_sum, ← expect_sum_comm, state_energy hu hu', Fintype.expect_const]

def bound (I J : Type*) [Fintype I] [Fintype J] (u γ : ℝ) :=
  Real.sqrt ((2 : ℝ)^Fintype.card J / 2^Fintype.card I * b0 u γ ^ Fintype.card I)

lemma bound_pos (I J : Type*) [Fintype I] [Fintype J] (u γ : ℝ) :
    0 < bound I J u γ := by
  unfold bound b0
  positivity

/-- A finite search may compare explicit weighted sums instead of eigenvalues. -/
def certificate (u γ : ℝ) (M : Code I J) : ℝ :=
  (Fintype.card (Bits J) : ℝ) * ∑ z, energy u γ M z

theorem certificate_mean (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (γ : ℝ) :
    (𝔼 M : Code I J, certificate u γ M) = (1 - mass (Bits J)) *
      ((2 : ℝ)^Fintype.card J / 2^Fintype.card I * b0 u γ ^ Fintype.card I) := by
  unfold certificate
  rw [← mul_expect, energy_mean I J hu hu' γ]
  unfold mass
  rw [cards, cards]
  ring

/-- In fact the root-mean-square full trace norm satisfies (12). -/
theorem cost_mean_sq (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (γ : ℝ) :
    (𝔼 M : Code I J, cost u γ M ^ 2) ≤
      (2 : ℝ)^Fintype.card J / 2^Fintype.card I * b0 u γ ^ Fintype.card I := by
  calc
    _ ≤ 𝔼 M : Code I J, certificate u γ M := expect_le_expect fun M _ => block_bound hu hu' γ M
    _ ≤ _ := by
      rw [certificate_mean I J hu hu' γ]
      exact mul_le_of_le_one_left (by unfold b0; positivity) (sub_le_self _ (mass_nonneg _))

/-- Equation (12) for arbitrary finite sets of input and output bit positions. -/
theorem hash_bound (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (γ : ℝ) :
    (𝔼 M : Code I J, cost u γ M) ≤ bound I J u γ := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun _ : Code I J => (1 : ℝ))
    (fun M => cost u γ M)
  simp only [one_mul, one_pow, Fintype.expect_const] at h
  exact Real.le_sqrt_of_sq_le (h.trans (cost_mean_sq I J hu hu' γ))

/-- Even the explicit squared upper bound can be required to be strictly below v². -/
theorem exists_certificate (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (γ : ℝ) :
    ∃ M : Code I J, certificate u γ M < bound I J u γ ^ 2 ∧ cost u γ M < bound I J u γ := by
  have hm : (𝔼 M : Code I J, certificate u γ M) < bound I J u γ ^ 2 := by
    rw [certificate_mean I J hu hu' γ]
    unfold bound
    rw [Real.sq_sqrt (by unfold b0; positivity)]
    exact mul_lt_of_lt_one_left (by unfold b0; positivity)
      (sub_lt_self _ (by unfold mass; positivity))
  obtain ⟨M, _, hM⟩ := exists_lt_of_expect_lt univ_nonempty hm
  refine ⟨M, hM, ?_⟩
  have hs := lt_of_le_of_lt (block_bound hu hu' γ M) hM
  nlinarith only [hs, bound_pos I J u γ]

/-- One and the same matrix, with both the non-strict and strict search bounds. -/
theorem exists_code (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) (γ : ℝ) :
    ∃ M : Code I J, cost u γ M ≤ bound I J u γ ∧ cost u γ M < 2 * bound I J u γ := by
  obtain ⟨M, _, h⟩ := exists_le_of_expect_le univ_nonempty (hash_bound I J hu hu' γ)
  exact ⟨M, h, h.trans_lt (by linarith [bound_pos I J u γ])⟩

end Estimate

#print axioms QGapHash.energy_mean
#print axioms QGapHash.cost_mean_sq
#print axioms QGapHash.hash_bound
#print axioms QGapHash.exists_certificate
#print axioms QGapHash.exists_code
end QGapHash

