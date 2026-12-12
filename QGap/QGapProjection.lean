import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted projection moments for arbitrary finite side information (Q15, Q16)

An amplitude v i x t purifies the input in a spectral basis i of the
reference, with eigenvalues p i. The index x is the measured space and t
is discarded. Real inversion at zero implements the support pseudoinverse.
The purification has no dimension bound. The reference is arbitrary in
the rank estimate, and its size enters the interpolation in Q15.

Theorems q15_identity and q16_identity compute the two quadratic traces
from the second moment in (37). Theorems q15_entropy and q16_entropy
use both moments and the actual measurement weights. They apply to every
output spectral decomposition. Existence follows from exists_outputR
and exists_outputB, using the Hermitian matrix spectral theorem. Logs are
natural throughout. Q16 here is the single-letter calculation (40).
The finite measurement design and the input spectral coordinates are
supplied as in the paper. The Q14 channel estimates are independent.
-/

noncomputable section

open scoped BigOperators ComplexConjugate
open Complex Finset

namespace QGapProjection

variable {A T R : Type*} [Fintype A] [Fintype T] [Fintype R] [DecidableEq R]

def bracket (v w : T → ℂ) : ℂ := ∑ t, v t * conj (w t)

def mass (v : T → ℂ) : ℝ := ∑ t, normSq (v t)

lemma mass_nonneg (v : T → ℂ) : 0 ≤ mass v :=
  sum_nonneg fun _ _ => normSq_nonneg _

lemma bracket_self (v : T → ℂ) : bracket v v = (mass v : ℂ) := by
  simp only [bracket, mass, mul_conj, ofReal_sum]

lemma bracket_conj (v w : T → ℂ) : conj (bracket v w) = bracket w v := by
  simp only [bracket, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

lemma bracket_cauchy (v w : T → ℂ) :
    normSq (bracket v w) ≤ mass v * mass w := by
  rw [normSq_eq_norm_sq]
  have ht := norm_sum_le (s := univ) (fun t => v t * conj (w t))
  simp only [norm_mul, norm_conj] at ht
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ht 2) ?_
  simpa only [mass, normSq_eq_norm_sq] using
    sum_mul_sq_le_sq_mul_sq univ (fun t => ‖v t‖) (fun t => ‖w t‖)

omit [DecidableEq R] in
lemma bracket_combination (c : R → ℂ) (v : R → T → ℂ) (y : T → ℂ) :
    bracket (fun t => ∑ i, c i * v i t) y = ∑ i, c i * bracket (v i) y := by
  simp only [bracket, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Weighted Bessel inequality, including zero eigenvectors. -/
lemma weighted_bessel (v : R → T → ℂ) (p : R → ℝ)
    (orth : ∀ i j, bracket (v i) (v j) = if i = j then (p i : ℂ) else 0)
    (y : T → ℂ) :
    ∑ i, (p i)⁻¹ * normSq (bracket (v i) y) ≤ mass y := by
  let c := fun i => (↑((p i)⁻¹) : ℂ) * bracket y (v i)
  let z := fun t => ∑ i, c i * v i t
  have hz (i : R) : bracket z (v i) = c i * (p i : ℂ) := by
    rw [bracket_combination]
    simp [orth]
  have hsame (i : R) : c i * bracket (v i) z = c i * bracket (v i) y := by
    by_cases hi : p i = 0
    · simp [c, hi]
    · rw [← bracket_conj, hz]
      simp [c, bracket_conj, mul_assoc, mul_comm, hi]
  have hzz : bracket z z = bracket z y := by
    change bracket (fun t => ∑ i, c i * v i t) z = bracket (fun t => ∑ i, c i * v i t) y
    rw [bracket_combination, bracket_combination]
    exact sum_congr rfl fun i _ => hsame i
  have hs : mass z = ∑ i, (p i)⁻¹ * normSq (bracket (v i) y) := by
    apply ofReal_inj.mp
    rw [← bracket_self, hzz, bracket_combination, ofReal_sum]
    refine sum_congr rfl ?_
    intro i _
    dsimp [c]
    rw [ofReal_mul, ← mul_conj, bracket_conj]
    ring
  have hzy : (bracket z y).re = mass z := by rw [← hzz, bracket_self, ofReal_re]
  have h := mass_nonneg (fun t => z t - y t)
  simp only [mass, normSq_sub, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← Complex.re_sum] at h
  change 0 ≤ mass z + mass y - 2 * (bracket z y).re at h
  rw [← hs, hzy] at *
  linarith

/-- R is in a spectral basis of its reduced density matrix. -/
structure Spectrum (v : R → A → T → ℂ) (p : R → ℝ) : Prop where
  diag : ∀ i j, ∑ a, bracket (v i a) (v j a) = if i = j then (p i : ℂ) else 0
  total : ∑ i, p i = 1

variable {v : R → A → T → ℂ} {p : R → ℝ}

lemma Spectrum.mass_eq (h : Spectrum v p) (i : R) : ∑ a, mass (v i a) = p i := by
  apply ofReal_inj.mp
  simpa only [bracket_self, ofReal_sum, ite_true] using h.diag i i

lemma Spectrum.nonneg (h : Spectrum v p) (i : R) : 0 ≤ p i := by
  rw [← h.mass_eq i]
  exact sum_nonneg fun _ _ => mass_nonneg _

/-- The (a,i),(b,j) entry after tracing out T. -/
def entry (v : R → A → T → ℂ) (i j : R) (a b : A) := bracket (v i a) (v j b)

/-- Tr[ρ_AR² (I_A ⊗ ρ_R⁺)] in coordinates, using Hermiticity. -/
def purity (v : R → A → T → ℂ) (p : R → ℝ) : ℝ :=
  ∑ i, (p i)⁻¹ * ∑ j, ∑ a, ∑ b, normSq (entry v i j a b)

lemma purity_le_reference (h : Spectrum v p) :
    purity v p ≤ Fintype.card R := by
  have ht (i : R) : ∑ j, ∑ a, ∑ b, normSq (entry v i j a b) ≤ p i := by
    calc
      _ ≤ ∑ j, ∑ a, ∑ b, mass (v i a) * mass (v j b) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => bracket_cauchy _ _
      _ = p i := by simp_rw [← mul_sum, ← sum_mul, h.mass_eq, ← mul_sum, h.total, mul_one]
  calc
    _ ≤ ∑ _ : R, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      refine (mul_le_mul_of_nonneg_left (ht i) (inv_nonneg.mpr (h.nonneg i))).trans ?_
      by_cases hi : p i = 0
      · simp [hi]
      · simp [hi]
    _ = _ := by simp

/-- Embed a test vector at one retained coordinate, then apply Bessel
to the entire A × T family. No dimension of T enters this inequality. -/
lemma Spectrum.column (h : Spectrum v p) (a : A) (y : T → ℂ) :
    ∑ i, (p i)⁻¹ * normSq (bracket (v i a) y) ≤ mass y := by
  classical
  let V := fun i (q : A × T) => v i q.1 q.2
  let Y := fun q : A × T => if q.1 = a then y q.2 else 0
  have hv (i j : R) : bracket (V i) (V j) = if i = j then (p i : ℂ) else 0 := by
    rw [← h.diag i j]
    simp only [V, bracket, Fintype.sum_prod_type]
  have he (i : R) : bracket (V i) Y = bracket (v i a) y := by
    simp [V, Y, bracket, Fintype.sum_prod_type_right, apply_ite]
  have hm : mass Y = mass y := by
    simp [mass, Y, Fintype.sum_prod_type_right, apply_ite]
  simpa only [he, hm] using weighted_bessel V p hv Y

lemma purity_le_measured (h : Spectrum v p) :
    purity v p ≤ Fintype.card A := by
  unfold purity
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ j, ∑ a : A, ∑ b, mass (v j b) := by
      refine sum_le_sum fun j _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun b _ => h.column a (v j b)
    _ = _ := by simp [h.mass_eq, ← mul_sum, h.total]

theorem purity_le_min (h : Spectrum v p) :
    purity v p ≤ min (Fintype.card A : ℝ) (Fintype.card R) :=
  le_min (purity_le_measured h) (purity_le_reference h)

#print axioms purity_le_min

variable {O B : Type*} [Fintype O] [Fintype B]

/-- The weighted mean of the entry-wise squared norms. -/
def moment (w : O → ℝ) (K : O → B → ℂ) (f : B → ℂ) :=
  ∑ o, w o * normSq (∑ x, K o x * f x)

def covariance (w : O → ℝ) (K : O → B → ℂ) (x y : B) :=
  ∑ o, (w o : ℂ) * (K o x * conj (K o y))

lemma moment_expand (w : O → ℝ) (K : O → B → ℂ) (f : B → ℂ) :
    (moment w K f : ℂ) = ∑ x, ∑ y, covariance w K x y * (f x * conj (f y)) := by
  simp only [moment, ofReal_sum, ofReal_mul, ← mul_conj, map_sum, map_mul,
    sum_mul, mul_sum, covariance]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun o _ => by ring

section Tensor

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- A and B in this formula are the two coefficients a,b of (37).
K l (x,y) denotes the (y,x) entry of L P_l, hence the conjugation
on the second factor implements the transposition of the indices. -/
def design (w : O → ℝ) (K : O → C × C → ℂ) (a b : ℝ) : Prop :=
  ∀ x y : C × C, covariance w K x y =
    (if x = y then (b : ℂ) else 0) +
    (if x.1 = x.2 ∧ y.1 = y.2 then (a : ℂ) else 0)

def weights (w : O → ℝ) (o : I → O) : ℝ := ∏ i, w (o i)

abbrev Pair (I C : Type*) := (I → C) × (I → C)

def tensor (K : O → C × C → ℂ) (o : I → O) (x : Pair I C) : ℂ :=
  ∏ i, K (o i) (x.1 i, x.2 i)

omit [Fintype C] [DecidableEq C] in
lemma tensor_covariance (w : O → ℝ) (K : O → C × C → ℂ) (x y : Pair I C) :
    covariance (weights w) (tensor K) x y =
      ∏ i, covariance w K (x.1 i, x.2 i) (y.1 i, y.2 i) := by
  simp only [covariance, Fintype.prod_sum, weights, tensor, ofReal_prod, map_prod,
    ← prod_mul_distrib]

abbrev Keep (S : Finset I) (C : Type*) := S → C
abbrev Drop (S : Finset I) (C : Type*) := {i // i ∉ S} → C

def split (S : Finset I) (C : Type*) : (I → C) ≃ Keep S C × Drop S C :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => C)

/-- Separate both copies by the same subset. The first coordinate is
the pair of retained strings, the second the pair of discarded strings. -/
def splitPair (S : Finset I) (C : Type*) :
    Pair I C ≃ (Keep S C × Keep S C) × (Drop S C × Drop S C) :=
  ((split S C).prodCongr (split S C)).trans (Equiv.prodProdProdComm _ _ _ _)

def compatible (S : Finset I) (x y : Pair I C) : Prop :=
  let X := splitPair S C x
  let Y := splitPair S C y
  X.1 = Y.1 ∧ X.2.1 = X.2.2 ∧ Y.2.1 = Y.2.2

instance (S : Finset I) (x y : Pair I C) : Decidable (compatible S x y) := by
  unfold compatible
  infer_instance

omit [Fintype C] [DecidableEq C] in
lemma compatible_iff (S : Finset I) (x y : Pair I C) :
    compatible S x y ↔ (∀ i ∈ S, (x.1 i, x.2 i) = (y.1 i, y.2 i)) ∧
        (∀ i ∈ Sᶜ, x.1 i = x.2 i ∧ y.1 i = y.2 i) := by
  change ((fun i : S => x.1 i, fun i : S => x.2 i) =
          (fun i : S => y.1 i, fun i : S => y.2 i) ∧
         (fun i : {i // i ∉ S} => x.1 i) = (fun i : {i // i ∉ S} => x.2 i) ∧
         (fun i : {i // i ∉ S} => y.1 i) = (fun i : {i // i ∉ S} => y.2 i)) ↔ _
  simp only [Prod.mk.injEq, funext_iff, Subtype.forall, mem_compl, forall_and]

def coeff (a b : ℝ) (S : Finset I) : ℝ := b ^ S.card * a ^ (Fintype.card I - S.card)

lemma prod_ite_const {s : Finset I} (p : I → Prop) [DecidablePred p] (c : ℂ) :
    (∏ i ∈ s, if p i then c else 0) = if ∀ i ∈ s, p i then c ^ s.card else 0 := by
  simp_rw [show ∀ i, (if p i then c else 0) = (if p i then (1 : ℂ) else 0) * c
    from fun i => by split_ifs <;> simp]
  rw [prod_mul_distrib, prod_boole, prod_const, ite_mul, one_mul, zero_mul]
  by_cases h : ∀ i ∈ s, p i <;> simp [h]

omit [Fintype C] in
lemma tensor_covariance_sum {w : O → ℝ} {K : O → C × C → ℂ} {a b : ℝ}
    (hd : design w K a b) (x y : Pair I C) :
    covariance (weights w) (tensor K) x y =
      ∑ S : Finset I, if compatible S x y then (coeff a b S : ℂ) else 0 := by
  rw [tensor_covariance]
  unfold design at hd
  simp_rw [hd]
  rw [Fintype.prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_ite_const, prod_ite_const, card_compl]
  simp only [coeff, compatible_iff, ofReal_mul, ofReal_pow]
  split_ifs <;> simp_all

/-- Marginal retained after a subset split. -/
def reducePair (S : Finset I) (f : Pair I C → ℂ) (ab : Keep S C × Keep S C) :=
  ∑ t : Drop S C, f ((splitPair S C).symm (ab, t, t))

lemma compatible_contract (S : Finset I) (f : Pair I C → ℂ) :
    ∑ x, ∑ y, (if compatible S x y then f x * conj (f y) else 0) =
       ∑ ab, (normSq (reducePair S f ab) : ℂ) := by
  let e := splitPair S C
  have hcontract (x : Pair I C) :
      ∑ y, (if compatible S x y then f x * conj (f y) else 0) =
        if (e x).2.1 = (e x).2.2 then f x * conj (reducePair S f (e x).1) else 0 := by
    rw [← Equiv.sum_comp e.symm]
    by_cases hx : (e x).2.1 = (e x).2.2
    · rw [Fintype.sum_prod_type]
      simp only [compatible, ← show e = splitPair S C from rfl, Equiv.apply_symm_apply,
        hx, true_and, ite_true, reducePair, map_sum, mul_sum]
      simp [ite_and, Fintype.sum_prod_type, e, Prod.ext_iff]
    · simp [compatible, ← show e = splitPair S C from rfl, hx]
  simp_rw [hcontract]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun ab _ => ?_
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, ← mul_conj]
  simp [reducePair, sum_mul, e]

lemma tensor_moment {w : O → ℝ} {K : O → C × C → ℂ} {a b : ℝ}
    (hd : design w K a b) (f : Pair I C → ℂ) :
    moment (weights w) (tensor K) f =
      ∑ S : Finset I, coeff a b S * ∑ ab, normSq (reducePair S f ab) := by
  apply ofReal_inj.mp
  rw [moment_expand]
  simp only [tensor_covariance_sum hd, sum_mul, ofReal_sum, ofReal_mul]
  conv_rhs => arg 2; ext S; rw [← compatible_contract]
  simp only [mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Trace out tensor factors outside S by moving them to the purifying index. -/
def reduce (v : R → (I → C) → T → ℂ) (S : Finset I)
    (i : R) (a : Keep S C) (q : Drop S C × T) :=
  v i ((split S C).symm (a, q.1)) q.2

variable {u : R → (I → C) → T → ℂ}

omit [DecidableEq C] in
lemma Spectrum.reduce (h : Spectrum u p) (S : Finset I) :
    Spectrum (QGapProjection.reduce u S) p := by
  refine ⟨fun i j => ?_, h.total⟩
  rw [← h.diag i j, ← Equiv.sum_comp (split S C).symm
    (fun x => bracket (u i x) (u j x))]
  simp only [QGapProjection.reduce, bracket, Fintype.sum_prod_type]

def entries (v : R → (I → C) → T → ℂ) (i j : R) (x : Pair I C) : ℂ :=
  entry v i j x.1 x.2

omit [DecidableEq C] [DecidableEq R] [Fintype R] in
lemma reduce_entries (S : Finset I) (i j : R) (a b : Keep S C) :
    reducePair S (entries u i j) (a,b) = entry (reduce u S) i j a b := by
  simp only [reducePair, entries, entry, reduce, bracket, Fintype.sum_prod_type]
  rfl

/-- Entry (i,j) of the unnormalized reference state (factor w removed). -/
def gamma (K : O → C × C → ℂ) (u : R → (I → C) → T → ℂ) (o : I → O) (i j : R) :=
  ∑ x, tensor K o x * entries u i j x

/-- Mean weighted quadratic trace, in the reference eigenbasis. -/
def projected (w : O → ℝ) (K : O → C × C → ℂ) (u : R → (I → C) → T → ℂ)
    (p : R → ℝ) :=
  ∑ o, weights w o * ∑ i, (p i)⁻¹ * ∑ j, normSq (gamma K u o i j)

omit [DecidableEq R] in
theorem projection_identity {w : O → ℝ} {K : O → C × C → ℂ} {a b : ℝ}
    (hd : design w K a b) (u : R → (I → C) → T → ℂ) (p : R → ℝ) :
    projected w K u p = ∑ S : Finset I, coeff a b S * purity (reduce u S) p := by
  simp only [projected, purity, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e := congrArg (fun z => (p i)⁻¹ * z) (tensor_moment hd (entries u i j))
  simp only [moment, Fintype.sum_prod_type, reduce_entries, mul_sum] at e
  simpa only [gamma, Fintype.sum_prod_type, mul_left_comm, mul_comm, mul_assoc] using e

#print axioms projection_identity


lemma min_interp {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) (hz' : z < 1) :
    min x y ≤ x ^ (1 - z) * y ^ z := by
  have hm : 0 ≤ min x y := le_min hx hy
  calc
    _ = (min x y) ^ (1 - z) * (min x y) ^ z := by
      rw [← Real.rpow_add_of_nonneg hm (sub_nonneg.mpr hz'.le) hz.le,
          sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow hm (min_le_left x y) (sub_nonneg.mpr hz'.le))
      (Real.rpow_le_rpow hm (min_le_right x y) hz.le)
      (Real.rpow_nonneg hm _) (Real.rpow_nonneg hx _)

lemma pow_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (z : ℝ) :
    (x ^ n) ^ z = (x ^ z) ^ n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

lemma coeff_sum (I : Type*) [Fintype I] [DecidableEq I] (a b : ℝ) :
    (∑ S : Finset I, coeff a b S) = (a+b) ^ Fintype.card I := by
  have e := Fintype.prod_add (fun _ : I => b) (fun _ => a)
  simpa [coeff, card_compl, add_comm] using e.symm

theorem projected_bound {w : O → ℝ} {K : O → C × C → ℂ} {a b : ℝ}
    (hd : design w K a b) (h : Spectrum u p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {e z : ℝ} (he : 0 ≤ e) (hr : (Fintype.card R : ℝ) ≤ e ^ Fintype.card I)
    (hz : 0 < z) (hz' : z < 1) :
    projected w K u p ≤
      (e ^ z * (a + b * (Fintype.card C : ℝ) ^ (1-z))) ^ Fintype.card I := by
  let M := (Fintype.card C : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  rw [projection_identity hd, mul_pow, ← coeff_sum I, mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hp := purity_le_min (h.reduce S)
  simp only [Keep, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at hp
  have hq : purity (reduce u S) p ≤ (M ^ #S) ^ (1-z) * (e ^ Fintype.card I) ^ z := by
    exact (hp.trans (min_le_min le_rfl hr)).trans
      (min_interp (pow_nonneg hM _) (pow_nonneg he _) hz hz')
  refine (mul_le_mul_of_nonneg_left hq (show 0 ≤ coeff a b S by unfold coeff; positivity)).trans ?_
  apply le_of_eq
  rw [pow_rpow hM, pow_rpow he]
  simp only [coeff, mul_pow, M]
  ring

lemma simplify_coefficient {D L z : ℝ} (hD : 0 < D) (hL : 0 < L) :
    D⁻¹ * (D*L) ^ (1-z) = L ^ (1-z) * D ^ (-z) := by
  rw [Real.mul_rpow hD.le hL.le, Real.rpow_sub hD, Real.rpow_one, Real.rpow_neg hD.le,
    ← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ hD.ne', div_eq_mul_inv, one_mul, mul_comm]

theorem projected_38 {w : O → ℝ} {K : O → C × C → ℂ} {a b : ℝ}
    (hd : design w K a b) (h : Spectrum u p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {D L e z : ℝ} (ha' : a ≤ 1) (hb' : b ≤ D⁻¹) (hD : 0 < D) (hL : 0 < L)
    (hM : (Fintype.card C : ℝ) = D * L) (he : 0 ≤ e)
    (hr : (Fintype.card R : ℝ) ≤ e ^ Fintype.card I)
    (hz : 0 < z) (hz' : z < 1) :
    projected w K u p ≤ (e ^ z * (1 + L ^ (1-z) * D ^ (-z))) ^ Fintype.card I := by
  refine (projected_bound hd h ha hb he hr hz hz').trans ?_
  rw [hM, ← simplify_coefficient hD hL]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (add_le_add ha' ?_) (by positivity)) _
  exact mul_le_mul_of_nonneg_right hb' (by positivity)

variable {Y : Type*} [Fintype Y]

/-- Entries of L W_l† W_l (including the rescaling). -/
def P (L : ℝ) (W : O → Y → C → ℂ) (l : O) (x y : C) :=
  (L : ℂ) * ∑ r, conj (W l r x) * W l r y

omit [Fintype O] [Fintype C] [DecidableEq C] in
lemma P_hermitian (L : ℝ) (W : O → Y → C → ℂ) (l : O) (x y : C) :
    conj (P L W l x y) = P L W l y x := by
  simp only [P, map_mul, map_sum, starRingEnd_self_apply, conj_ofReal, mul_comm]

/-- The two-copy equation in (37), with the swap in the second term. -/
def Second (w : O → ℝ) (W : O → Y → C → ℂ) (L a b : ℝ) : Prop :=
  ∀ x y u v, ∑ l, (w l : ℂ) * (P L W l x y * P L W l u v) =
    (if x = y ∧ u = v then (a : ℂ) else 0) +
    (if x = v ∧ u = y then (b : ℂ) else 0)

def traced (L : ℝ) (W : O → Y → C → ℂ) (l : O) (x : C × C) := P L W l x.2 x.1

variable {W : O → Y → C → ℂ} {w : O → ℝ} {L a b : ℝ}

omit [Fintype C] in
lemma Second.traced (h : Second w W L a b) :
    design w (QGapProjection.traced L W) a b := by
  intro x y
  simp only [covariance, QGapProjection.traced, P_hermitian]
  rw [h x.2 x.1 y.1 y.2]
  simp [Prod.ext_iff, and_comm, eq_comm, add_comm]

def rows (W : O → Y → C → ℂ) (o : I → O) (r : I → Y) (x : I → C) :=
  ∏ i, W (o i) (r i) (x i)

omit [Fintype O] [Fintype C] [DecidableEq C] in
/-- Tensorized row contraction, independent of the input. -/
lemma tensor_traced (o : I → O) (x : Pair I C) :
    tensor (traced L W) o x = (L : ℂ) ^ Fintype.card I *
        ∑ r, rows W o r x.1 * conj (rows W o r x.2) := by
  simp only [tensor, traced, P, prod_mul_distrib, prod_const, card_univ,
    Fintype.prod_sum, rows, map_prod, mul_comm]

/-- The actual projected reference marginal without the outer factor w.
The output basis r is traced, exactly as in Q15. -/
def outputR (L : ℝ) (W : O → Y → C → ℂ) (u : R → (I → C) → T → ℂ)
    (o : I → O) (i j : R) : ℂ :=
  (L : ℂ) ^ Fintype.card I *
    ∑ r, ∑ x, ∑ y, rows W o r x * entry u i j x y * conj (rows W o r y)

omit [Fintype O] [DecidableEq C] [DecidableEq R] [Fintype R] in
lemma outputR_gamma (o : I → O) (i j : R) :
    outputR L W u o i j = gamma (traced L W) u o i j := by
  simp only [outputR, gamma, tensor_traced, Fintype.sum_prod_type, entries, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype O] [DecidableEq C] [DecidableEq R] [Fintype R] in
lemma outputR_conj (o : I → O) (i j : R) :
    conj (outputR L W u o i j) = outputR L W u o j i := by
  simp only [outputR, entry, map_mul, map_sum, map_pow, conj_ofReal, bracket_conj,
    starRingEnd_self_apply]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The diagonal sum in Tr(Γ_{o,R}² ρ_R⁺). -/
def traceR (L : ℝ) (W : O → Y → C → ℂ) (u : R → (I → C) → T → ℂ)
    (p : R → ℝ) (o : I → O) : ℂ :=
  ∑ i, (↑((p i)⁻¹) : ℂ) * ∑ j, outputR L W u o i j * outputR L W u o j i

omit [DecidableEq C] [DecidableEq R] in
lemma traceR_projected (w : O → ℝ) :
    (∑ o, (weights w o : ℂ) * traceR L W u p o) =
      (projected w (traced L W) u p : ℂ) := by
  simp only [traceR, projected, ofReal_sum, ofReal_mul, ← mul_conj, ← outputR_gamma,
    outputR_conj]

omit [DecidableEq R] in
theorem q15_identity (h : Second w W L a b) (u : R → (I → C) → T → ℂ) (p : R → ℝ) :
    (∑ o, (weights w o : ℂ) * traceR L W u p o) =
      ((∑ S : Finset I, coeff a b S * purity (reduce u S) p : ℝ) : ℂ) := by
  rw [traceR_projected, projection_identity h.traced]

#print axioms q15_identity
#print axioms projected_38

def alpha (M D : ℝ) := M * (M * D - 1) / (D * (M^2 - 1))
def beta (M D : ℝ) := M * (M - D) / (D * (M^2 - 1))

lemma coefficients {M D L : ℝ} (hM : M = D * L) (hD : 1 ≤ D) (hL : 2 ≤ L) :
    0 < alpha M D ∧ alpha M D ≤ 1 ∧ 0 ≤ beta M D ∧ beta M D ≤ D⁻¹ := by
  have d : 0 < D := by linarith
  have dm : D*2 ≤ M := hM ▸ mul_le_mul_of_nonneg_left hL d.le
  have m : 2 ≤ M := by linarith
  have md : 1 < M*D := by nlinarith
  have m2 : 0 < M^2 - 1 := by nlinarith
  have hd := mul_pos d m2
  unfold alpha beta
  refine ⟨div_pos (mul_pos (by linarith) (by linarith)) hd, ?_,
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le, ?_⟩
  · rw [div_le_iff₀ hd]
    nlinarith
  · rw [div_le_iff₀ hd, ← mul_assoc, inv_mul_cancel₀ d.ne']
    nlinarith

lemma inv_diag (x : ℝ) : x⁻¹ * normSq (x : ℂ) = x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [normSq_ofReal, hx]

lemma diagonal_identity (p : R → ℝ) (ht : ∑ i, p i = 1) :
    (∑ i, (p i)⁻¹ * ∑ j, normSq (if i = j then (p i : ℂ) else 0)) = 1 := by
  simpa [apply_ite, inv_diag, -normSq_ofReal] using ht

lemma trivial_purity [Unique A] (h : Spectrum v p) : purity v p = 1 := by
  have hd (i j : R) :
      entry v i j default default = if i = j then (p i : ℂ) else 0 := by
    simpa [entry] using h.diag i j
  simpa [purity, hd] using diagonal_identity p h.total

lemma purity_nonneg (h : Spectrum v p) : 0 ≤ purity v p :=
  sum_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr (h.nonneg i))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => normSq_nonneg _)

omit [DecidableEq C] in
lemma subset_sum_pos (h : Spectrum u p) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < ∑ S : Finset I, coeff a b S * purity (reduce u S) p := by
  have : IsEmpty (↥(∅ : Finset I)) := ⟨fun i => Finset.notMem_empty _ i.2⟩
  apply sum_pos' (fun S _ => mul_nonneg (show 0 ≤ coeff a b S by unfold coeff; positivity)
    (purity_nonneg (h.reduce S)))
  refine ⟨∅, mem_univ _, ?_⟩
  rw [trivial_purity (h.reduce ∅)]
  simpa [coeff] using pow_pos ha (Fintype.card I)

/-- Q15, including the physical row formula and the exact coefficients.
Logarithms here are natural, so converting both sides to bits divides by log 2.
The Jensen bound of relative entropy by this logarithm is separate. -/
theorem q15 {e z : ℝ}
    (h : Spectrum u p)
    (hd : Second w W L (alpha (Fintype.card C) (Fintype.card Y))
                        (beta (Fintype.card C) (Fintype.card Y)))
    (hD : 1 ≤ (Fintype.card Y : ℝ)) (hL : 2 ≤ L)
    (hM : (Fintype.card C : ℝ) = (Fintype.card Y : ℝ) * L)
    (he : 0 < e) (hr : (Fintype.card R : ℝ) ≤ e ^ Fintype.card I)
    (hz : 0 < z) (hz' : z < 1) :
    let t := (∑ o, (weights w o : ℂ) * traceR L W u p o)
    t.im = 0 ∧ 0 < t.re ∧
      Real.log t.re ≤ (Fintype.card I : ℝ) *
        (z * Real.log e + Real.log (1 + L ^ (1-z) * (Fintype.card Y : ℝ) ^ (-z))) := by
  obtain ⟨ha,ha',hb,hb'⟩ := coefficients hM hD hL
  have d : 0 < (Fintype.card Y : ℝ) := by linarith
  have l : 0 < L := by linarith
  have ht : 0 < projected w (traced L W) u p := by
    rw [projection_identity hd.traced]
    exact subset_sum_pos h ha hb
  have hu := projected_38 hd.traced h ha.le hb ha' hb' d l hM he.le hr hz hz'
  have hlog := Real.log_le_log ht hu
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_rpow he] at hlog
  simp only [traceR_projected, ofReal_im, ofReal_re]
  exact ⟨trivial, ht, hlog⟩

#print axioms q15

end Tensor

section Retained

variable {C Y H K : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [Fintype H]
    [DecidableEq H] [Fintype K] [DecidableEq K]
variable {W : O → Y → C → ℂ} {w : O → ℝ} {L a b : ℝ}

/-- Keeping the measured quantum output, with both output indices exposed. -/
def kept (L : ℝ) (W : O → Y → C → ℂ) (o : O × Y × Y) (x : C × C) :=
  (L : ℂ) * W o.1 o.2.1 x.1 * conj (W o.1 o.2.2 x.2)

def repeatWeight (w : O → ℝ) (o : O × Y × Y) := w o.1

omit [Fintype C] in
lemma Second.kept (h : Second w W L a b) :
    design (repeatWeight w) (QGapProjection.kept L W) b a := by
  intro x y
  have e : covariance (repeatWeight w) (QGapProjection.kept L W) x y =
      ∑ o, (w o : ℂ) * (P L W o y.1 x.1 * P L W o x.2 y.2) := by
    simp only [covariance, Fintype.sum_prod_type, repeatWeight, QGapProjection.kept,
      P, map_mul, starRingEnd_self_apply, conj_ofReal]
    refine sum_congr rfl fun o _ => ?_
    rw [mul_mul_mul_comm (L : ℂ) _ (L : ℂ) _, sum_mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e, h y.1 x.1 x.2 y.2]
  simp [Prod.ext_iff, and_comm, eq_comm]

lemma design.moment_single {F : O → C × C → ℂ} (hd : design w F a b)
    (f : C × C → ℂ) :
    moment w F f = a * normSq (∑ t, f (t,t)) + b * ∑ x, normSq (f x) := by
  apply ofReal_inj.mp
  unfold design at hd
  rw [moment_expand]
  simp only [hd, add_mul, sum_add_distrib, ofReal_add, ofReal_mul, ofReal_sum]
  rw [add_comm]
  congr 1
  · simp only [Fintype.sum_prod_type, ite_and, ite_mul, zero_mul]
    simp [← mul_conj, map_sum, sum_mul, mul_sum]
    exact sum_comm
  · simp [← mul_conj, mul_sum]

/-- The normalized maximally mixed K factor, in coordinates. -/
def mixed (f : H × H → ℂ) (x : (H × K) × (H × K)) :=
  if x.1.2 = x.2.2 then (↑((Fintype.card K : ℝ)⁻¹) : ℂ) * f (x.1.1, x.2.1) else 0

omit [DecidableEq H] in
lemma mixed_trace [Nonempty K] (f : H × H → ℂ) :
    ∑ t : H × K, mixed f (t,t) = ∑ h, f (h,h) := by
  have hk : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mixed, Fintype.sum_prod_type, hk]

omit [DecidableEq H] in
lemma mixed_square (f : H × H → ℂ) :
    (∑ x : (H × K) × (H × K), normSq (mixed f x)) =
      (Fintype.card K : ℝ)⁻¹ * ∑ x, normSq (f x) := by
  simp only [Fintype.sum_prod_type, mixed, apply_ite, normSq_zero,
    normSq_mul, normSq_ofReal, sum_ite_eq, mem_univ, ite_true]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  by_cases hk : (Fintype.card K : ℝ) = 0
  · simp [hk]
  · rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]

variable {U : O → Y → H × K → ℂ} {ψ : R → H → T → ℂ}

def inputB (ψ : R → H → T → ℂ) (i j : R) (q : H × H) :=
  entry ψ i j q.1 q.2

/-- Entry (y,i),(z,j) of L(W_l ⊗ I)(ξ_HB' ⊗ π_K)(W_l† ⊗ I), before
multiplication by the comparison weight w_l. -/
def outputB (L : ℝ) (U : O → Y → H × K → ℂ) (ψ : R → H → T → ℂ) (l : O)
    (i j : R) (y z : Y) : ℂ :=
  ∑ x, kept L U (l,y,z) x * mixed (inputB ψ i j) x

omit [Fintype R] [DecidableEq R] [Fintype O] [Fintype Y] [DecidableEq H] in
lemma outputB_conj (l : O) (i j : R) (y z : Y) :
    conj (outputB L U ψ l i j y z) = outputB L U ψ l j i z y := by
  simp only [outputB, map_sum]
  refine Fintype.sum_equiv (Equiv.prodComm (H × K) (H × K)) _ _ fun q => ?_
  change _ = kept L U (l,z,y) (q.2,q.1) * mixed (inputB ψ j i) (q.2,q.1)
  simp only [kept, mixed, inputB, entry, map_mul, apply_ite, conj_ofReal,
    starRingEnd_self_apply, map_zero, bracket_conj]
  by_cases h : q.1.2 = q.2.2
  · rw [ite_eq_left h, ite_eq_left h.symm]
    ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

omit [Fintype R] [DecidableEq R] in
lemma meanB_pair [Nonempty K] (hd : Second w U L a b) (i j : R) :
    (∑ l, w l * ∑ y, ∑ z, normSq (outputB L U ψ l i j y z)) =
      b * normSq (∑ h, entry ψ i j h h) +
      a * (Fintype.card K : ℝ)⁻¹ * ∑ h, ∑ h', normSq (entry ψ i j h h') := by
  have e := hd.kept.moment_single (mixed (K := K) (inputB ψ i j))
  rw [mixed_trace, mixed_square, ← mul_assoc] at e
  simp only [moment, repeatWeight, Fintype.sum_prod_type, mul_sum, inputB] at e
  simpa only [outputB, inputB, Fintype.sum_prod_type, mul_sum] using e

/-- Tr[Γ_{l,YB'}² (I_Y ⊗ ξ_{B'}⁺)]. -/
def traceB (L : ℝ) (U : O → Y → H × K → ℂ) (ψ : R → H → T → ℂ)
    (p : R → ℝ) (l : O) : ℂ :=
  ∑ i, (↑((p i)⁻¹) : ℂ) * ∑ j, ∑ y, ∑ z,
    outputB L U ψ l i j y z * outputB L U ψ l j i z y

omit [Fintype O] [DecidableEq H] [DecidableEq R] in
lemma traceB_real (l : O) :
    traceB L U ψ p l =
    ((∑ i, (p i)⁻¹ * ∑ j, ∑ y, ∑ z, normSq (outputB L U ψ l i j y z) : ℝ) : ℂ) := by
  simp only [traceB, ofReal_sum, ofReal_mul, ← mul_conj, outputB_conj]

theorem q16_identity [Nonempty K] (hd : Second w U L a b) (h : Spectrum ψ p) :
    (∑ l, (w l : ℂ) * traceB L U ψ p l) =
      ((b + a / (Fintype.card K : ℝ) * purity ψ p : ℝ) : ℂ) := by
  simp only [traceB_real, ← ofReal_mul, ← ofReal_sum]
  apply ofReal_inj.mpr
  have e (i j : R) := meanB_pair (ψ := ψ) hd i j
  have e' := sum_congr (s₁ := univ) rfl fun (i : R) _ =>
    congrArg ((p i)⁻¹ * ·) (sum_congr (s₁ := univ) rfl fun (j : R) _ => e i j)
  conv_lhs =>
    simp only [mul_sum]
    rw [sum_comm]
    arg 2; ext i; rw [sum_comm]
  simp only [entry, h.diag, sum_add_distrib, ← mul_sum, mul_add] at e'
  conv_rhs => lhs; rw [← mul_one b, ← diagonal_identity p h.total]
  simpa only [purity, entry, mul_sum, mul_add, sum_add_distrib, mul_comm,
    mul_left_comm, mul_assoc, div_eq_mul_inv] using e'

#print axioms q16_identity

lemma q16_scalar {D H K L a b t : ℝ} (hh : 0 ≤ H) (hk : 0 < K) (hd : 0 < D)
    (hl : 0 < L) (he : H*K = D*L) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb' : b ≤ D⁻¹)
    (ht : t ≤ H) :
    D * (b + a / K * t) ≤ 1 + H^2 / L := by
  calc
    _ ≤ D * (D⁻¹ + 1 / K * H) := by
      refine mul_le_mul_of_nonneg_left (add_le_add hb' ?_) hd.le
      exact (mul_le_mul_of_nonneg_left ht (div_nonneg ha hk.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha' hk.le) hh)
    _ = 1 + H^2 / L := by
      rw [mul_add, mul_inv_cancel₀ hd.ne']
      congr 1
      field_simp
      nlinarith [congrArg (fun x => x*H) he]

/-- Q16, one-site weighted trace bound before relative-entropy Jensen.
The physical dimension relation is h k = D L. -/
theorem q16 [Nonempty K] (h : Spectrum ψ p)
    (hd : Second w U L (alpha (Fintype.card (H × K)) (Fintype.card Y))
                        (beta (Fintype.card (H × K)) (Fintype.card Y)))
    (hD : 1 ≤ (Fintype.card Y : ℝ)) (hL : 2 ≤ L)
    (hM : (Fintype.card H : ℝ) * (Fintype.card K : ℝ) = (Fintype.card Y : ℝ) * L) :
    let t := (∑ l, (w l : ℂ) * traceB L U ψ p l)
    t.im = 0 ∧ 0 < t.re ∧
      Real.log ((Fintype.card Y : ℝ) * t.re) ≤
        Real.log (1 + (Fintype.card H : ℝ)^2 / L) := by
  have d : 0 < (Fintype.card Y : ℝ) := by linarith
  have l : 0 < L := by linarith
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  have hm : (Fintype.card (H × K) : ℝ) = (Fintype.card Y : ℝ) * L := by
    simpa [Fintype.card_prod] using hM
  obtain ⟨ha,ha',hb,hb'⟩ := coefficients hm hD hL
  have hbpos : 0 < beta (Fintype.card (H × K)) (Fintype.card Y) := by
    have h2 : (Fintype.card Y : ℝ)*2 ≤ Fintype.card (H × K) :=
      hm ▸ mul_le_mul_of_nonneg_left hL d.le
    unfold beta
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos d (by nlinarith))
  have ht := add_pos_of_pos_of_nonneg hbpos
    (mul_nonneg (div_nonneg ha.le hk.le) (purity_nonneg h))
  simp only [q16_identity hd h, ofReal_re, ofReal_im]
  exact ⟨trivial, ht, Real.log_le_log (mul_pos d ht)
    (q16_scalar (by positivity) hk d l hM ha.le ha' hb' (purity_le_measured h))⟩

#print axioms q16

end Retained

section Entropy

variable {X Z : Type*} [Fintype X] [Fintype Z] [DecidableEq X]

/-- A spectral decomposition of each unnormalized block F o.
No lower bound on eigenvalues is assumed. -/
structure Blocks (F : O → Z → Z → ℂ) (s : O → X → ℝ) (U : O → Z → X → ℂ) : Prop where
  nonneg : ∀ o a, 0 ≤ s o a
  orth : ∀ o a b, ∑ x, conj (U o x a) * U o x b = if a = b then (1 : ℂ) else 0
  decomp : ∀ o x y, F o x y = ∑ a, (s o a : ℂ) * U o x a * conj (U o y a)

variable {F : O → Z → Z → ℂ} {s : O → X → ℝ} {U : O → Z → X → ℂ}

omit [Fintype O] in
lemma Blocks.unit (h : Blocks F s U) (o : O) (a : X) :
    ∑ x, normSq (U o x a) = 1 := by
  apply ofReal_inj.mp
  simpa only [ofReal_sum, ofReal_one, ← mul_conj, mul_comm, ite_true] using h.orth o a a

omit [Fintype O] in
lemma Blocks.diagonal (h : Blocks F s U) (o : O) (x : Z) :
    (F o x x).re = ∑ a, s o a * normSq (U o x a) := by
  simp only [h.decomp, mul_assoc, mul_conj, ← ofReal_mul, re_sum, ofReal_re]

omit [Fintype O] in
lemma Blocks.square (h : Blocks F s U) (o : O) (x : Z) :
    (∑ y, F o x y * F o y x).re = ∑ a, s o a ^ 2 * normSq (U o x a) := by
  have term (a b : X) :
      ∑ y, (s o a : ℂ) * U o x a * conj (U o y a) *
        ((s o b : ℂ) * U o y b * conj (U o x b)) =
       if a = b then (↑(s o a ^ 2 * normSq (U o x a)) : ℂ) else 0 := by
    calc
      _ = ((s o a : ℂ) * U o x a * ((s o b : ℂ) * conj (U o x b))) *
            ∑ y, conj (U o y a) * U o y b := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [h.orth]
        by_cases hab : a = b
        · subst b
          simp only [ofReal_mul, ofReal_pow, ← mul_conj, ite_true]
          ring
        · simp [hab]
  have e : ∑ y, F o x y * F o y x = (↑(∑ a, s o a ^ 2 * normSq (U o x a)) : ℂ) := by
    simp only [h.decomp, sum_mul_sum, ofReal_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    simp [term]
  rw [e, ofReal_re]

def entropy (p : R → ℝ) := -∑ i, p i * Real.log (p i)

/-- For an outcome o the true weight is w o * sum (s o), with the
spectrum divided by that sum. Zero-weight outcomes have contribution zero. -/
def condEntropy (w : O → ℝ) (s : O → X → ℝ) :=
  ∑ o, w o * (∑ a, s o a) * entropy (fun a => s o a / ∑ b, s o b)

omit [DecidableEq X] in
lemma entropy_rescale (v : X → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ a, v a) * entropy (fun a => v a / ∑ b, v b) =
      entropy v + (∑ a, v a) * Real.log (∑ a, v a) := by
  let t := ∑ i, v i
  have e (a : X) : -(t * (v a / t * Real.log (v a / t))) =
      -(v a * Real.log (v a)) + v a * Real.log t := by
    by_cases ha : v a = 0
    · simp [ha]
    · have ht : 0 < t :=
        (lt_of_le_of_ne (hv a) (Ne.symm ha)).trans_le
          (single_le_sum (f := v) (fun i _ => hv i) (mem_univ a))
      rw [Real.log_div ha ht.ne', ← mul_assoc, mul_div_cancel₀ _ ht.ne']
      ring
  have he := sum_congr (s₁ := univ) rfl fun i _ => e i
  simpa only [t, entropy, mul_neg, sum_neg_distrib, sum_add_distrib, ← mul_sum,
    ← sum_mul] using he

lemma xlogx_lower {t : ℝ} (h : 0 ≤ t) : t - 1 ≤ t * Real.log t := by
  rcases h.eq_or_lt with ht|ht
  · subst t; simp
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr ht)) ht.le
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ ht.ne'] at he
  linarith

def atom (w : O → ℝ) (s : O → X → ℝ) (U : O → Z → X → ℂ) (q : O × X × Z) :=
  w q.1 * s q.1 q.2.1 * normSq (U q.1 q.2.2 q.2.1)

def Marginal (w : O → ℝ) (F : O → Z → Z → ℂ) (π : Z → R) (p : R → ℝ) : Prop :=
  ∀ f : R → ℝ, ∑ o, w o * ∑ x, (F o x x).re * f (π x) = ∑ i, p i * f i

def chi (w : O → ℝ) (F : O → Z → Z → ℂ) (π : Z → R) (p : R → ℝ) (D : ℝ) :=
  ∑ o, w o * ∑ x, (D * (p (π x))⁻¹) * (∑ y, F o x y * F o y x).re

def ratio (s : O → X → ℝ) (π : Z → R) (p : R → ℝ) (D : ℝ) (q : O × X × Z) :=
  D * s q.1 q.2.1 / p (π q.2.2)

variable {w : O → ℝ} {π : Z → R} {p : R → ℝ} {D : ℝ}

omit [DecidableEq R] [Fintype R] in
lemma Blocks.chi_eq (h : Blocks F s U) :
    chi w F π p D = ∑ q, atom w s U q * ratio s π p D q := by
  simp only [chi, h.square, atom, ratio, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq R] in
lemma Blocks.push (h : Blocks F s U) (hm : Marginal w F π p) (f : R → ℝ) :
    ∑ q, atom w s U q * f (π q.2.2) = ∑ i, p i * f i := by
  rw [← hm f]
  simp only [atom, Fintype.sum_prod_type, h.diagonal, sum_mul, mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Blocks.forget (h : Blocks F s U) (w : O → ℝ) (f : O → X → ℝ) :
    ∑ q, atom w s U q * f q.1 q.2.1 = ∑ o, w o * ∑ a, s o a * f o a := by
  simp only [atom, Fintype.sum_prod_type, ← sum_mul, ← mul_sum, h.unit, one_mul, mul_assoc]

omit [DecidableEq R] in
lemma Blocks.total (h : Blocks F s U) (hm : Marginal w F π p) (hp : ∑ i, p i = 1) :
    ∑ q, atom w s U q = 1 := by
  simpa [hp] using h.push hm (fun _ => 1)

omit [DecidableEq R] in
lemma Blocks.entropy_lower (h : Blocks F s U) (hm : Marginal w F π p)
    (hp : ∑ i, p i = 1) (hw : ∀ o, 0 ≤ w o) (hw' : ∑ o, w o = 1) :
    -(∑ q, atom w s U q * Real.log (s q.1 q.2.1)) ≤ condEntropy w s := by
  have ht : ∑ o, w o * ∑ a, s o a = 1 := by
    simpa [h.total hm hp] using (h.forget w (fun _ _ => 1)).symm
  rw [h.forget w (fun o a => Real.log (s o a))]
  calc
    _ = ∑ o, w o * (entropy (s o) + ((∑ a, s o a) - 1)) := by
      simp only [entropy, mul_add, mul_neg, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
        sum_neg_distrib, ht, hw', sub_self, add_zero]
    _ ≤ _ := by
      refine sum_le_sum fun o _ => ?_
      rw [mul_assoc, entropy_rescale _ (h.nonneg o)]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (xlogx_lower (sum_nonneg fun _ _ => h.nonneg _ _))) (hw o)

omit [Fintype O] in
lemma Blocks.atom_nonneg (h : Blocks F s U) (hw : ∀ o, 0 ≤ w o) (q : O × X × Z) :
    0 ≤ atom w s U q :=
  mul_nonneg (mul_nonneg (hw _) (h.nonneg _ _)) (normSq_nonneg _)

lemma Blocks.support (h : Blocks F s U) (hm : Marginal w F π p) (hw : ∀ o, 0 ≤ w o)
    (q : O × X × Z) (hq : atom w s U q ≠ 0) :
    0 < s q.1 q.2.1 ∧ 0 < p (π q.2.2) := by
  have ha := (h.atom_nonneg hw q).lt_of_ne (Ne.symm hq)
  have hs : s q.1 q.2.1 ≠ 0 := by
    intro he
    exact hq (by simp [atom, he])
  refine ⟨(h.nonneg _ _).lt_of_ne (Ne.symm hs), ?_⟩
  let f := fun i : R => if i = π q.2.2 then (1 : ℝ) else 0
  have hf (i : R) : 0 ≤ f i := by unfold f; split_ifs <;> simp
  have hh := single_le_sum (s := univ) (f := fun t => atom w s U t * f (π t.2.2))
    (fun t _ => mul_nonneg (h.atom_nonneg hw t) (hf _)) (mem_univ q)
  rw [h.push hm f] at hh
  apply ha.trans_le
  simpa [f, mul_ite] using hh

/-- Scalar Jensen tangent at the exact positive mean. -/
lemma log_ratio_aux {d l p t : ℝ} (hd : 0 < d) (hl : 0 < l)
    (hp : 0 < p) (ht : 0 < t) :
    Real.log d + Real.log l - Real.log p ≤
      Real.log t + (d * l / p) * t⁻¹ - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos (div_pos (mul_pos hd hl) hp) ht)
  rw [Real.log_div (by positivity) ht.ne', Real.log_div (by positivity) hp.ne',
    Real.log_mul hd.ne' hl.ne', div_eq_mul_inv _ t] at h
  linarith

/-- Quantum Jensen and the actual outcome probabilities, in spectral
coordinates. π forgets the optional retained factor of dimension D. -/
theorem Blocks.entropy_bound (h : Blocks F s U) (hm : Marginal w F π p)
    (hp : ∑ i, p i = 1) (hw : ∀ o, 0 ≤ w o) (hw' : ∑ o, w o = 1)
    (hd : 0 < D) (ht : 0 < chi w F π p D) :
    entropy p + Real.log D - condEntropy w s ≤ Real.log (chi w F π p D) := by
  let t := chi w F π p D
  have ha (q : O × X × Z) :
      atom w s U q * (Real.log D + Real.log (s q.1 q.2.1) - Real.log (p (π q.2.2))) ≤
        atom w s U q * (Real.log t + ratio s π p D q * t⁻¹ - 1) := by
    by_cases hq : atom w s U q = 0
    · simp [hq]
    · obtain ⟨hs, hπ⟩ := h.support hm hw q hq
      exact mul_le_mul_of_nonneg_left (log_ratio_aux hd hs hπ ht) (h.atom_nonneg hw q)
  have e := sum_le_sum (s := univ) fun q _ => ha q
  have et : ∑ q, atom w s U q * ratio s π p D q = t := h.chi_eq.symm
  have hp' := h.push hm (fun i => Real.log (p i))
  simp only [mul_sub, mul_add, mul_one, ← mul_assoc, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, h.total hm hp, hp', et, one_mul] at e
  have hb := h.entropy_lower hm hp hw hw'
  unfold entropy
  dsimp [t] at e
  rw [mul_inv_cancel₀ ht.ne'] at e
  linarith

#print axioms Blocks.entropy_bound

end Entropy

section EntropicProjection

variable {I C Y X T : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] [Fintype Y] [Fintype X] [DecidableEq X] [Fintype T]

/-- The single-copy equation in (37). -/
def First (w : O → ℝ) (W : O → Y → C → ℂ) (L : ℝ) : Prop :=
  ∀ x y, ∑ o, (w o : ℂ) * P L W o x y = if x = y then 1 else 0

variable {w : O → ℝ} {W : O → Y → C → ℂ} {L : ℝ}
    {u : R → (I → C) → T → ℂ} {p : R → ℝ}

omit [Fintype C] in
lemma First.tensor (h : First w W L) (x y : I → C) :
    (∑ o, (weights w o : ℂ) * QGapProjection.tensor (traced L W) o (x,y)) =
      if x = y then 1 else 0 := by
  have e := Fintype.prod_sum (fun i o => (w o : ℂ) * P L W o (y i) (x i))
  unfold First at h
  rw [show (∑ o, (weights w o : ℂ) * QGapProjection.tensor (traced L W) o (x,y)) =
      ∏ i, ∑ o, (w o : ℂ) * P L W o (y i) (x i) by
        simp only [e, weights, QGapProjection.tensor, traced, ofReal_prod, prod_mul_distrib]]
  simp [h, prod_boole, funext_iff, eq_comm]

lemma First.averageR (h : First w W L) (hs : Spectrum u p) (i j : R) :
    (∑ o, (weights w o : ℂ) * outputR L W u o i j) =
      if i = j then (p i : ℂ) else 0 := by
  simp only [outputR_gamma, gamma, mul_sum]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type, ← mul_assoc, ← sum_mul, h.tensor, ite_mul,
    one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, entries, entry, hs.diag]

lemma First.marginalR (h : First w W L) (hs : Spectrum u p) :
    Marginal (weights w) (outputR L W u) id p := by
  intro f
  simp only [id, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have e := congrArg Complex.re (h.averageR hs i i)
  simp only [re_sum, mul_re, ofReal_im, ofReal_re, zero_mul, sub_zero, ite_true] at e
  rw [← e, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq C] [DecidableEq R] in
lemma chiR :
    chi (weights w) (outputR L W u) id p 1 =
      (∑ o, (weights w o : ℂ) * traceR L W u p o).re := by
  simp only [chi, id, one_mul, traceR, re_sum, mul_re, ofReal_im, ofReal_re, zero_mul, sub_zero]

/-- Equation (38), including the Jensen step and the actual outcome entropy.
The ancillary reference may have dimension up to e^|I|. -/
theorem q15_entropy {e z : ℝ} (h : Spectrum u p)
    (hw : ∀ o, 0 ≤ w o) (hw' : ∑ o, w o = 1) (hf : First w W L)
    (hd : Second w W L (alpha (Fintype.card C) (Fintype.card Y))
                        (beta (Fintype.card C) (Fintype.card Y)))
    (hD : 1 ≤ (Fintype.card Y : ℝ)) (hL : 2 ≤ L)
    (hM : (Fintype.card C : ℝ) = (Fintype.card Y : ℝ) * L)
    (he : 0 < e) (hr : (Fintype.card R : ℝ) ≤ e ^ Fintype.card I)
    (hz : 0 < z) (hz' : z < 1)
    {s : (I → O) → X → ℝ} {V : (I → O) → R → X → ℂ}
    (hb : Blocks (outputR L W u) s V) :
    entropy p - condEntropy (weights w) s ≤ (Fintype.card I : ℝ) *
      (z * Real.log e + Real.log (1 + L ^ (1-z) * (Fintype.card Y : ℝ) ^ (-z))) := by
  obtain ⟨_,ht,hlog⟩ := q15 h hd hD hL hM he hr hz hz'
  have hwt (o : I → O) : 0 ≤ weights w o := prod_nonneg fun i _ => hw _
  have hn : ∑ o : I → O, weights w o = 1 := by
    simpa [weights, hw'] using (Fintype.prod_sum (fun (_ : I) o => w o)).symm
  have hc : 0 < chi (weights w) (outputR L W u) id p 1 := by rw [chiR]; exact ht
  have e := hb.entropy_bound (hf.marginalR h) h.total hwt hn zero_lt_one hc
  rw [Real.log_one, add_zero, chiR] at e
  exact e.trans hlog

#print axioms q15_entropy

end EntropicProjection

section EntropicRetained

variable {Y X T H K : Type*} [Fintype Y] [Fintype X] [DecidableEq X] [Fintype T]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
variable {w : O → ℝ} {W : O → Y → H × K → ℂ} {L : ℝ}
    {ψ : R → H → T → ℂ} {p : R → ℝ}

def blockB (L : ℝ) (W : O → Y → H × K → ℂ) (ψ : R → H → T → ℂ)
    (o : O) (x y : R × Y) :=
  outputB L W ψ o x.1 y.1 x.2 y.2

omit [Fintype H] [Fintype K] in
lemma First.keep (h : First w W L) (q : (H × K) × (H × K)) :
    (∑ o, (w o : ℂ) * ∑ y, kept L W (o,y,y) q) =
      if q.1 = q.2 then (1 : ℂ) else 0 := by
  calc
    _ = ∑ o, (w o : ℂ) * P L W o q.2 q.1 := by
      simp only [kept, P, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h q.2 q.1]; simp [eq_comm]

lemma First.averageB [Nonempty K] (h : First w W L) (hs : Spectrum ψ p) (i j : R) :
    (∑ o, (w o : ℂ) * ∑ y, outputB L W ψ o i j y y) =
      if i = j then (p i : ℂ) else 0 := by
  have step (o : O) :
      (∑ y, outputB L W ψ o i j y y) =
        ∑ x, (∑ y, kept L W (o,y,y) x) * mixed (inputB ψ i j) x := by
    simp only [outputB, sum_mul]
    exact sum_comm
  simp_rw [step]
  rw [show (∑ o, (w o : ℂ) * ∑ x, (∑ y, kept L W (o,y,y) x) * mixed (inputB ψ i j) x) =
      (∑ x, (∑ o, (w o : ℂ) * ∑ y, kept L W (o,y,y) x) * mixed (inputB ψ i j) x) by
        simp only [mul_sum, sum_mul, mul_assoc]
        rw [sum_comm]]
  simp_rw [h.keep]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mixed_trace,
    inputB, entry, hs.diag]

lemma First.marginalB [Nonempty K] (h : First w W L) (hs : Spectrum ψ p) :
    Marginal w (blockB L W ψ) Prod.fst p := by
  intro f
  simp only [blockB, Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have e := congrArg Complex.re (h.averageB hs i i)
  simp only [re_sum, mul_re, ofReal_im, ofReal_re, zero_mul, sub_zero, ite_true] at e
  rw [← e]
  simp only [sum_mul, mul_sum, mul_assoc]

omit [DecidableEq H] [DecidableEq R] in
lemma chiB (D : ℝ) :
    chi w (blockB L W ψ) Prod.fst p D =
      D * (∑ o, (w o : ℂ) * traceB L W ψ p o).re := by
  simp only [chi, blockB, Fintype.sum_prod_type, traceB, re_sum, mul_re,
    ofReal_im, ofReal_re, zero_mul, sub_zero, mul_sum]
  refine sum_congr rfl fun o _ => sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The conditional entropy estimate for Q16 with the true outcome law,
for one fixed letter. No bound on the dimension of B' is used. -/
theorem q16_entropy [Nonempty K] (h : Spectrum ψ p)
    (hw : ∀ o, 0 ≤ w o) (hw' : ∑ o, w o = 1) (hf : First w W L)
    (hd : Second w W L (alpha (Fintype.card (H × K)) (Fintype.card Y))
                        (beta (Fintype.card (H × K)) (Fintype.card Y)))
    (hD : 1 ≤ (Fintype.card Y : ℝ)) (hL : 2 ≤ L)
    (hM : (Fintype.card H : ℝ) * (Fintype.card K : ℝ) = (Fintype.card Y : ℝ) * L)
    {s : O → X → ℝ} {V : O → (R × Y) → X → ℂ}
    (hb : Blocks (blockB L W ψ) s V) :
    entropy p + Real.log (Fintype.card Y : ℝ) - condEntropy w s ≤
      Real.log (1 + (Fintype.card H : ℝ)^2 / L) := by
  obtain ⟨_,ht,hlog⟩ := q16 h hd hD hL hM
  have hpos : 0 < (Fintype.card Y : ℝ) := by linarith
  have hc : 0 < chi w (blockB L W ψ) Prod.fst p (Fintype.card Y) := by
    rw [chiB]
    exact mul_pos hpos ht
  have e := hb.entropy_bound (hf.marginalB h) h.total hw hw' hpos hc
  rw [chiB] at e
  exact e.trans hlog

#print axioms q16_entropy

end EntropicRetained

section SpectralExistence

open scoped Matrix

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

omit [Fintype O] in
/-- Produce the spectral data from the row amplitudes using the Hermitian
matrix spectral theorem. The side systems can be of different sizes. -/
lemma blocks_of_gram (F : O → Z → Z → ℂ) (g : O → Z → T → ℂ)
    (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ l i j, F l i j = (c : ℂ) * bracket (g l i) (g l j)) :
    ∃ (s : O → Z → ℝ) (V : O → Z → Z → ℂ), Blocks F s V := by
  let M := fun l => Matrix.of (g l)
  let H := fun l => Matrix.isHermitian_mul_conjTranspose_self (M l)
  let U := fun l => (H l).eigenvectorUnitary
  refine ⟨fun l a => c * (H l).eigenvalues a, fun l i a => (U l).val i a,
    fun l a => mul_nonneg hc (Matrix.eigenvalues_self_mul_conjTranspose_nonneg (M l) a),
    fun l a b => ?_, fun l i j => ?_⟩
  · have e := congrArg (fun N : Matrix Z Z ℂ => N a b) (Unitary.coe_star_mul_self (U l))
    simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.one_apply] using e
  · have e : bracket (g l i) (g l j) =
        ∑ a, (U l).val i a * ((H l).eigenvalues a : ℂ) * conj ((U l).val j a) := by
      change (M l * (M l)ᴴ) i j = _
      conv_lhs => rw [(H l).spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Function.comp_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Complex.star_def]
      rfl
    rw [hg, e, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [ofReal_mul]; ring

variable {C I Y H K : Type*} [Fintype I] [DecidableEq I] [Fintype C] [Fintype Y]
    [Fintype H] [Fintype K] [DecidableEq K]

omit [Fintype O] in
lemma exists_outputR (L : ℝ) (hl : 0 ≤ L) (W : O → Y → C → ℂ)
    (u : R → (I → C) → T → ℂ) :
    ∃ (s : (I → O) → R → ℝ) (V : (I → O) → R → R → ℂ), Blocks (outputR L W u) s V := by
  let g := fun (l : I → O) (i : R) (q : (I → Y) × T) =>
    ∑ x, rows W l q.1 x * u i x q.2
  apply blocks_of_gram _ g (L ^ Fintype.card I) (pow_nonneg hl _)
  intro l i j
  simp only [outputR, entry, bracket, g, Fintype.sum_prod_type, ofReal_pow,
    map_sum, map_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype O] in
lemma exists_outputB [DecidableEq Y] (L : ℝ) (hl : 0 ≤ L) (W : O → Y → H × K → ℂ)
    (ψ : R → H → T → ℂ) :
    ∃ (s : O → R × Y → ℝ) (V : O → R × Y → R × Y → ℂ), Blocks (blockB L W ψ) s V := by
  let g := fun (l : O) (i : R × Y) (q : K × T) =>
    ∑ x, W l i.2 (x,q.1) * ψ i.1 x q.2
  apply blocks_of_gram _ g (L * (Fintype.card K : ℝ)⁻¹) (by positivity)
  intro l i j
  simp only [blockB, outputB, kept, mixed, inputB, Fintype.sum_prod_type,
    mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [entry, bracket, g, Fintype.sum_prod_type, ofReal_mul,
    map_sum, map_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms exists_outputR
#print axioms exists_outputB

end SpectralExistence
end QGapProjection
