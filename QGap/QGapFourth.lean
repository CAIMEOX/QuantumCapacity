import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The fourth moment step of EST-Q, Section Q9

All laws here are finite, with arbitrary real probabilities, including zero
weights. A fresh copy of the noise is used on unread columns only. The base
sample retains the already read noise, the data, and all masks including J.
No conditioning on unknown events is assumed available to the old predictor.
-/

open Finset
noncomputable section
namespace QGapFourth

structure Law (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

namespace Law
variable {α β : Type*} [Fintype α] [Fintype β] (P : Law α) (Q : Law β)

def E (f : α → ℝ) : ℝ := ∑ a, P.p a * f a

theorem mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : P.E f ≤ P.E g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg a)

theorem congr {f g : α → ℝ} (h : ∀ a, f a = g a) : P.E f = P.E g := by
  rw [funext h]

@[simp] theorem const (c : ℝ) : P.E (fun _ => c) = c := by
  rw [E, ← sum_mul, P.total, one_mul]

theorem add (f g : α → ℝ) : P.E (fun a => f a + g a) = P.E f + P.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (f g : α → ℝ) : P.E (fun a => f a - g a) = P.E f - P.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem scale (c : ℝ) (f : α → ℝ) : P.E (fun a => c * f a) = c * P.E f := by
  simp only [E, mul_sum, mul_left_comm c]

theorem div (f : α → ℝ) (c : ℝ) : P.E (fun a => f a / c) = P.E f / c := by
  simp only [E, div_eq_mul_inv, ← mul_assoc, sum_mul]

theorem sumE {ι : Type*} (s : Finset ι) (f : α → ι → ℝ) :
    P.E (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, P.E (fun a => f a i) := by
  simp only [E, mul_sum]
  exact sum_comm

def prod : Law (α × β) where
  p z := P.p z.1 * Q.p z.2
  nonneg z := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, Q.total, mul_one, P.total]

theorem prodE (f : α × β → ℝ) :
    (P.prod Q).E f = P.E (fun a => Q.E (fun b => f (a, b))) := by
  simp only [E, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

def uniform (ι : Type*) [Fintype ι] [Nonempty ι] : Law ι where
  p _ := (Fintype.card ι : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hn]

theorem uniformE {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (uniform ι).E f = (∑ i, f i) / Fintype.card ι := by
  simp only [E, uniform, ← mul_sum, div_eq_mul_inv]
  exact mul_comm ..

theorem swap (f : α → β → ℝ) :
    P.E (fun a => Q.E (fun b => f a b)) = Q.E (fun b => P.E (fun a => f a b)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm ..

theorem cs (f g : α → ℝ) :
    P.E (fun a => f a * g a) ≤
    Real.sqrt (P.E (fun a => (f a)^2)) * Real.sqrt (P.E (fun a => (g a)^2)) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun a => Real.sqrt (P.p a) * f a) (fun a => Real.sqrt (P.p a) * g a)
  have eq (a : α) : Real.sqrt (P.p a) * f a * (Real.sqrt (P.p a) * g a) =
      P.p a * (f a * g a) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (P.nonneg a)]
  simpa only [eq, mul_pow, Real.sq_sqrt (P.nonneg _), E] using h

/-- The defining test identities for a finite conditional mean. -/
structure IsMean {D : Type*} (R : α → D) (X m : α → ℝ) : Prop where
  known : ∀ a b, R a = R b → m a = m b
  test : ∀ f : α → ℝ, (∀ a b, R a = R b → f a = f b) →
    P.E (fun a => m a * f a) = P.E (fun a => X a * f a)

theorem nested {D D' : Type*} {R : α → D} {R' : α → D'} {X m n : α → ℝ}
    (hm : P.IsMean R X m) (hn : P.IsMean R' X n)
    (hrefine : ∀ a b, R' a = R' b → R a = R b) :
    P.E (fun a => (n a - m a)^2) = P.E (fun a => (n a)^2) - P.E (fun a => (m a)^2) := by
  have hcross : P.E (fun a => n a * m a) = P.E (fun a => (m a)^2) := by
    rw [hn.test m (fun a b h => hm.known a b (hrefine a b h)), ← hm.test m hm.known]
    simp only [sq]
  calc
    _ = P.E (fun a => (n a)^2 - 2 * (n a * m a) + (m a)^2) := by
      apply P.congr
      intro a
      ring
    _ = _ := by rw [P.add, P.sub, P.scale, hcross]; ring

end Law

section Noise
variable {Θ ι : Type*} [Fintype Θ] {γ K : ℝ} (Q : Law Θ)

/-- Only the first and paired moments of the fresh noise are used. -/
structure Noise (Q : Law Θ) (B : Θ → ι → ℝ) (γ : ℝ) : Prop where
  sign : ∀ t j, (B t j)^2 = 1
  first : ∀ j, Q.E (fun t => B t j) = γ
  pair : ∀ j k, j ≠ k → Q.E (fun t => B t j * B t k) = γ^2

def err (x y : ℝ) : ℝ := if x = y then 0 else 1

theorem err_nonneg (x y : ℝ) : 0 ≤ err x y := by
  unfold err
  split <;> norm_num

theorem sign_product {x y : ℝ} (hx : x^2 = 1) (hy : y^2 = 1) :
    x * y = 1 - 2 * err x y := by
  unfold err
  split
  · next heq => subst y; linarith
  · next hne =>
    have hz : (x - y) * (x + y) = 0 := by nlinarith
    have hsum := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
    nlinarith

def signal (B : Θ → ι → ℝ) (s : Finset ι) (v : ι → ℝ) (t : Θ) :=
  ∑ j ∈ s, v j * B t j

variable {Q} {B : Θ → ι → ℝ}

theorem signal_first (hB : Noise Q B γ) (s : Finset ι) (v : ι → ℝ)
    (x : ℝ) (hx : x^2 = 1) (hv : ∀ j ∈ s, (v j)^2 = 1) :
    Q.E (fun t => x * signal B s v t) =
      γ * ((s.card : ℝ) - 2 * ∑ j ∈ s, err x (v j)) := by
  calc
    _ = Q.E (fun t => ∑ j ∈ s, (x * v j) * B t j) := by
      apply Q.congr
      intro t
      simp only [signal, mul_sum, mul_assoc]
    _ = ∑ j ∈ s, γ * (1 - 2 * err x (v j)) := by
      rw [Q.sumE]
      apply sum_congr rfl
      intro j hj
      rw [Q.scale, hB.first, sign_product hx (hv j hj), mul_comm]
    _ = _ := by simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]

theorem signal_second [DecidableEq ι] (hB : Noise Q B γ) (s : Finset ι)
    (v : ι → ℝ) (hv : ∀ j ∈ s, (v j)^2 = 1) :
    Q.E (fun t => (signal B s v t)^2) ≤
      (s.card : ℝ) * (1 + (s.card : ℝ) * γ^2) := by
  have pairBound (j : ι) (hj : j ∈ s) (k : ι) (hk : k ∈ s) :
      Q.E (fun t => (v j * B t j) * (v k * B t k)) ≤
        (if j = k then 1 else 0) + γ^2 := by
    by_cases h : j = k
    · subst k
      simp only [← sq, mul_pow, hv j hj, hB.sign, one_pow, Q.const, ite_true]
      exact le_add_of_nonneg_right (sq_nonneg γ)
    · simp only [h, ite_false, zero_add]
      calc
        _ = Q.E (fun t => (v j * v k) * (B t j * B t k)) :=
          Q.congr (fun _ => mul_mul_mul_comm ..)
        _ = (v j * v k) * γ^2 := by rw [Q.scale, hB.pair j k h]
        _ ≤ γ^2 := mul_le_of_le_one_left (sq_nonneg γ)
          (by nlinarith [hv j hj, hv k hk, sq_nonneg (v j - v k)])
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s, Q.E (fun t => (v j * B t j) * (v k * B t k)) := by
      simp only [signal, sq, sum_mul, mul_sum, Q.sumE]
      exact sum_comm
    _ ≤ ∑ j ∈ s, ∑ k ∈ s, ((if j = k then 1 else 0 : ℝ) + γ^2) :=
      sum_le_sum (fun j hj => sum_le_sum (pairBound j hj))
    _ = ∑ _j ∈ s, (1 + (s.card : ℝ) * γ^2) := by
      apply sum_congr rfl
      intro j hj
      simp [sum_add_distrib, hj]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- A single possibly repeated row, conditional on all data other than fresh noise.
We retain the harmless diagonal overestimate k² in place of k(k−1). -/
theorem row_gain [DecidableEq ι] (hB : Noise Q B γ) (s : Finset ι) (v : ι → ℝ)
    (x : ℝ) (hx : x^2 = 1) (hv : ∀ j ∈ s, (v j)^2 = 1)
    (hk : (s.card : ℝ) ≤ 4 * K) :
    γ^2 * ((s.card : ℝ) - 4 * (∑ j ∈ s, err x (v j)) - (4 * K * γ^2) * s.card) ≤
    Q.E (fun t => 2 * γ * (x * signal B s v t) - γ^2 * (signal B s v t)^2) := by
  rw [Q.sub, Q.scale (2 * γ), Q.scale (γ^2), signal_first hB s v x hx hv]
  have hs := mul_le_mul_of_nonneg_left (signal_second hB s v hv) (sq_nonneg γ)
  have hk' := mul_le_mul_of_nonneg_left hk (show 0 ≤ γ^4 * (s.card : ℝ) by positivity)
  linarith only [hs, hk']

end Noise

/-- F carries the common side information F' of Q9. The values of V₀ off T
are unused. The component J is deliberately absent from the matching view. -/
structure Data (ι D : Type*) where
  F : D
  X : ι → ℝ
  Y : ι → ℝ
  V₀ : ι → ℝ
  S : Finset ι
  T : Finset ι
  J : Finset ι
  xSign : ∀ i, (X i)^2 = 1
  ySign : ∀ i, (Y i)^2 = 1

structure Pick (ι : Type*) where
  keep : Finset ι
  row : ι → ι
  sign : ι → ℝ

abbrev View (ι D : Type*) := D × Finset ι × Finset ι × (ι → ℝ) × (ι → ℝ)
abbrev Rule (ι D : Type*) := View ι D → Pick ι

namespace Data
variable {ι D : Type*} [DecidableEq ι] (a : Data ι D) (R : Rule ι D)

def masked (s : Finset ι) (v : ι → ℝ) := fun j => if j ∈ s then v j else 0

def view : View ι D := (a.F, a.S, a.T, masked a.S a.X, masked a.T a.V₀)

def visible (b : ι → ℝ) : ι → ℝ :=
  fun j => if j ∈ a.T then a.V₀ j else a.Y j * b j

def old (b : ι → ℝ) := (a.F, a.J, masked a.J (a.visible b))

def richer (i : ι) (b : ι → ℝ) :=
  (a.old b, a.S, a.T, masked (a.S.erase i) a.X, masked a.T a.V₀)

def cols := a.J ∩ (R a.view).keep
def fiber (i : ι) := a.cols R |>.filter (fun j => (R a.view).row j = i)
def occupied := (a.cols R).image (R a.view).row
def signedY (j : ι) := (R a.view).sign j * a.Y j
def mistake (j : ι) := err (a.X ((R a.view).row j)) (a.signedY R j)
def used (i : ι) : ℝ := if i ∈ a.occupied R then 1 else 0

def rowSignal (i : ι) (b : ι → ℝ) :=
  ∑ j ∈ a.fiber R i, (R a.view).sign j * masked a.J (a.visible b) j

/-- The partial match from Q8.3. The multiplicity bound is imposed before
seeing J. No injectivity and no bound on the number of distinct records. -/
structure Valid (K : ℝ) : Prop where
  unread : ∀ j ∈ (R a.view).keep, j ∉ a.T
  unpinned : ∀ j ∈ (R a.view).keep, (R a.view).row j ∉ a.S
  signs : ∀ j ∈ (R a.view).keep, ((R a.view).sign j)^2 = 1
  cap : ∀ i, (((R a.view).keep.filter (fun j => (R a.view).row j = i)).card : ℝ) ≤ 4 * K

variable {a R} {K : ℝ}

theorem kept {i j : ι} (hj : j ∈ a.fiber R i) : j ∈ (R a.view).keep :=
  (mem_inter.mp (mem_filter.mp hj).1).2

theorem pinned_zero (h : a.Valid R K) {i : ι} (hi : i ∈ a.S) (b : ι → ℝ) :
    a.rowSignal R i b = 0 := by
  apply sum_eq_zero
  intro j hj
  have hu := h.unpinned j (kept hj)
  rw [(mem_filter.mp hj).2] at hu
  exact (hu hi).elim

/-- On pinned rows both signals vanish. Otherwise the richer record recovers
the matching view, the mask J, and the noisy bits in J. -/
theorem signal_known {a' : Data ι D} (h : a.Valid R K) (h' : a'.Valid R K)
    {i : ι} {b b' : ι → ℝ} (heq : a.richer i b = a'.richer i b') :
    a.rowSignal R i b = a'.rowSignal R i b' := by
  simp only [richer, old, Prod.mk.injEq] at heq
  obtain ⟨⟨hf, hj, hv⟩, hs, ht, hx, hv₀⟩ := heq
  by_cases hi : i ∈ a.S
  · rw [pinned_zero h hi, pinned_zero h' (hs ▸ hi)]
  have hi' : i ∉ a'.S := hs ▸ hi
  rw [erase_eq_of_notMem hi, erase_eq_of_notMem hi'] at hx
  have hz : a.view = a'.view := by
    simp only [view, Prod.mk.injEq]
    exact ⟨hf, hs, ht, hx, hv₀⟩
  have hs' : a.fiber R i = a'.fiber R i := by rw [fiber, fiber, cols, cols, hz, hj]
  rw [rowSignal, rowSignal, hs', hz, hv]

theorem signal_eq {Θ : Type*} (h : a.Valid R K) (i : ι) (B : Θ → ι → ℝ) (t : Θ) :
    a.rowSignal R i (B t) = signal B (a.fiber R i) (a.signedY R) t := by
  apply sum_congr rfl
  intro j hj
  have hJ := (mem_inter.mp (mem_filter.mp hj).1).1
  simp [masked, visible, hJ, h.unread j (kept hj), signedY, mul_assoc]

theorem outside_zero {i : ι} (hi : i ∉ a.occupied R) (b : ι → ℝ) :
    a.rowSignal R i b = 0 := by
  apply sum_eq_zero
  intro j hj
  exact (hi (mem_image.mpr ⟨j, mem_filter.mp hj⟩)).elim

variable [Fintype ι]

def cost (a : Data ι D) (R : Rule ι D) : ℝ :=
  (Fintype.card ι : ℝ) - ((R a.view).keep.card : ℝ) +
  ∑ j ∈ (R a.view).keep, a.mistake R j

theorem used_total (a : Data ι D) (R : Rule ι D) :
    (∑ i, a.used R i) = ((a.occupied R).card : ℝ) := by
  simp [used]

theorem fiber_total (a : Data ι D) (R : Rule ι D) :
    (∑ i, ((a.fiber R i).card : ℝ)) = ((a.cols R).card : ℝ) := by
  simpa [fiber] using sum_fiberwise (a.cols R) (R a.view).row (fun _ => (1 : ℝ))

theorem mistakes_total (a : Data ι D) (R : Rule ι D) :
    (∑ i, ∑ j ∈ a.fiber R i, err (a.X i) (a.signedY R j)) ≤
      ∑ j ∈ (R a.view).keep, a.mistake R j := by
  calc
    _ = ∑ i, ∑ j ∈ a.fiber R i, a.mistake R j := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j hj
      rw [mistake, (mem_filter.mp hj).2]
    _ = ∑ j ∈ a.cols R, a.mistake R j := sum_fiberwise _ _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => err_nonneg ..)

end Data

namespace Data
variable {ι D Θ : Type*} [DecidableEq ι] [Fintype Θ]
  {a : Data ι D} {R : Rule ι D} {K γ : ℝ} {Q : Law Θ} {B : Θ → ι → ℝ}

def payoff (a : Data ι D) (R : Rule ι D) (γ : ℝ) (i : ι) (b : ι → ℝ) : ℝ :=
  2 * γ * (a.X i * a.rowSignal R i b) - γ^2 * (a.rowSignal R i b)^2

theorem gain_one (h : a.Valid R K) (hB : Noise Q B γ) (i : ι) :
    γ^2 * (((a.fiber R i).card : ℝ) -
      4 * (∑ j ∈ a.fiber R i, err (a.X i) (a.signedY R j)) -
      (4 * K * γ^2) * (a.fiber R i).card) ≤ Q.E (fun t => a.payoff R γ i (B t)) := by
  have hcap : ((a.fiber R i).card : ℝ) ≤ 4 * K := by
    refine le_trans ?_ (h.cap i)
    exact_mod_cast card_le_card (filter_subset_filter _ inter_subset_right)
  have hsg : ∀ j ∈ a.fiber R i, (a.signedY R j)^2 = 1 := by
    intro j hj
    rw [signedY, mul_pow, h.signs j (kept hj), a.ySign j, mul_one]
  simpa only [payoff, signal_eq h i B] using
    row_gain hB (a.fiber R i) (a.signedY R) (a.X i) (a.xSign i) hsg hcap

variable [Fintype ι] [Nonempty ι]

def rate (a : Data ι D) : ℝ := (a.J.card : ℝ) / Fintype.card ι
def penalty (a : Data ι D) (R : Rule ι D) : ℝ := a.cost R / Fintype.card ι
def coverage (a : Data ι D) (R : Rule ι D) : ℝ :=
  ((a.occupied R).card : ℝ) / Fintype.card ι

theorem card_pos_real (ι : Type*) [Fintype ι] [Nonempty ι] :
    0 < (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos (α := ι))

omit [DecidableEq ι] in
theorem rate_le_one (a : Data ι D) : a.rate ≤ 1 :=
  (div_le_one (card_pos_real ι)).mpr (by exact_mod_cast card_le_univ a.J)

theorem coverage_le_rate (a : Data ι D) (R : Rule ι D) : a.coverage R ≤ a.rate := by
  apply div_le_div_of_nonneg_right _ (card_pos_real ι).le
  exact_mod_cast le_trans card_image_le (card_le_card inter_subset_left)

/-- Average payoff over the true rows. The missing columns and mismatches are
charged against the entire original match, so J can be an arbitrary mask. -/
theorem gain (h : a.Valid R K) (hB : Noise Q B γ) (hK : 0 ≤ K) :
    γ^2 * (a.rate - 4 * a.penalty R - 4 * K * γ^2) ≤
    (Law.uniform ι).E (fun i => Q.E (fun t => a.payoff R γ i (B t))) := by
  have hmiss : (a.J.card : ℝ) - (Fintype.card ι - ((R a.view).keep.card : ℝ))
      ≤ ((a.cols R).card : ℝ) := by
    have heq : ((a.cols R).card : ℝ) + (a.J ∪ (R a.view).keep).card =
        (a.J.card : ℝ) + (R a.view).keep.card := by
      exact_mod_cast card_inter_add_card_union a.J (R a.view).keep
    have hle : ((a.J ∪ (R a.view).keep).card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast card_le_univ _
    linarith
  have hd : ((R a.view).keep.card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast card_le_univ _
  have hc : ((a.cols R).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast card_le_univ _
  have hmul := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * K * γ^2 by positivity)
  have hsum := sum_le_sum (s := (univ : Finset ι)) (fun i _ => gain_one h hB i)
  simp only [← mul_sum, sum_sub_distrib, fiber_total] at hsum
  rw [Law.uniformE, le_div_iff₀ (card_pos_real ι)]
  refine le_trans ?_ hsum
  rw [rate, penalty, cost, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg γ)
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ (card_pos_real ι).ne', mul_assoc,
      div_mul_cancel₀ _ (card_pos_real ι).ne']
  linarith only [hmiss, hd, hmul, mistakes_total a R]

end Data

def e₂ (γ δ e₁ : ℝ) : ℝ :=
  Real.sqrt (e₁ + γ^2) * (Real.sqrt (1 + e₁) + Real.sqrt (1 + γ^2 + 2 * δ / γ^2))

def e₃ (γ δ δ₀ K e₁ : ℝ) : ℝ := 4 * δ₀ + 4 * K * γ^2 + e₂ γ δ e₁

def R₄ (γ δ δ₀ K e₁ : ℝ) : ℝ := γ^4 * e₃ γ δ δ₀ K e₁ / 3 + 2 * γ^6 + 2 * δ

namespace Law
variable {α : Type*} [Fintype α] (P : Law α) {m n u : α → ℝ}
  {γ δ δ₀ K e₁ l : ℝ}

/-- Upper bound from the quartic budget with the quartic term discarded. -/
theorem rough (hg : 0 < γ) (hsmall : γ^2 ≤ 1 / 4) (hl : l ≤ 1)
    (hEnt : P.E (fun a => (m a)^2) + P.E (fun a => (m a)^4) / 6 ≤
      2 * δ + (γ^2 + γ^4/6 + 2 * γ^6) * l) :
    P.E (fun a => (m a)^2) ≤ γ^2 * (1 + γ^2 + 2 * δ / γ^2) := by
  have hf : 0 ≤ P.E (fun a => (m a)^4) :=
    sum_nonneg (fun a _ => mul_nonneg (P.nonneg _) (by positivity))
  have hc := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ γ^2 + γ^4/6 + 2 * γ^6 by positivity)
  have ht := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ γ^4 by positivity)
  rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hg.ne')]
  linarith only [hEnt, hf, hc, ht, show 0 ≤ γ^4 by positivity]

theorem cs_squares {d u v : ℝ} (hg : 0 < γ)
    (hd : P.E (fun a => (n a - m a)^2) ≤ γ^2 * d)
    (hn' : P.E (fun a => (n a)^2) ≤ γ^2 * u)
    (hm : P.E (fun a => (m a)^2) ≤ γ^2 * v) :
    P.E (fun a => |(n a)^2 - (m a)^2|) ≤
      γ^2 * (Real.sqrt d * (Real.sqrt u + Real.sqrt v)) := by
  have cross (f : α → ℝ) (r : ℝ) (hf : P.E (fun a => (f a)^2) ≤ γ^2 * r) :
      P.E (fun a => |n a - m a| * |f a|) ≤
        (γ * Real.sqrt d) * (γ * Real.sqrt r) := by
    have h := P.cs (fun a => |n a - m a|) (fun a => |f a|)
    simp only [sq_abs] at h
    refine h.trans ?_
    have h' := mul_le_mul (Real.sqrt_le_sqrt hd) (Real.sqrt_le_sqrt hf)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simpa only [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hg.le] using h'
  calc
    _ ≤ P.E (fun a => |n a - m a| * |n a| + |n a - m a| * |m a|) := by
      apply P.mono
      intro a
      rw [sq_sub_sq, abs_mul, ← mul_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_add_le (n a) (m a)) (abs_nonneg _)
    _ ≤ _ := by
      rw [P.add]
      linarith only [cross n _ hn', cross m _ hm]

/-- Equation (24), for any two predictors related by conditional projection. -/
theorem change_of_squares (hg : 0 < γ) (hl : l ≤ 1)
    (hproj : P.E (fun a => (n a - m a)^2) =
        P.E (fun a => (n a)^2) - P.E (fun a => (m a)^2))
    (hn : P.E (fun a => (n a)^2) ≤ γ^2 * (l + e₁))
    (hm : P.E (fun a => (m a)^2) ≤ γ^2 * (1 + γ^2 + 2 * δ / γ^2))
    (hnear : γ^2 * l - γ^4 ≤ P.E (fun a => (m a)^2)) :
    P.E (fun a => |(n a)^2 - (m a)^2|) ≤ γ^2 * e₂ γ δ e₁ := by
  have hd : P.E (fun a => (n a - m a)^2) ≤ γ^2 * (e₁ + γ^2) := by
    rw [hproj]
    linarith only [hn, hnear]
  have hn' : P.E (fun a => (n a)^2) ≤ γ^2 * (1 + e₁) :=
    hn.trans (mul_le_mul_of_nonneg_left (add_le_add_left hl _) (sq_nonneg γ))
  exact P.cs_squares hg hd hn' hm

theorem occupied_transfer (hu : ∀ a, u a = 0 ∨ u a = 1)
    (hgain : γ^2 * (l - 4 * δ₀ - 4 * K * γ^2) ≤ P.E (fun a => u a * (n a)^2))
    (hchange : P.E (fun a => |(n a)^2 - (m a)^2|) ≤ γ^2 * e₂ γ δ e₁) :
    γ^2 * (l - e₃ γ δ δ₀ K e₁) ≤ P.E (fun a => u a * (m a)^2) := by
  have h : P.E (fun a => u a * (n a)^2) ≤
      P.E (fun a => u a * (m a)^2 + |(n a)^2 - (m a)^2|) := by
    apply P.mono
    intro a
    rcases hu a with hz | ho
    · simpa only [hz, zero_mul, zero_add] using abs_nonneg ((n a)^2 - (m a)^2)
    · rw [ho, one_mul, one_mul]
      linarith only [le_abs_self ((n a)^2 - (m a)^2)]
  rw [P.add] at h
  unfold e₃
  linarith only [h, hgain, hchange]

/-- Tangency is used only on occupied rows. No hypothesis that the indicator
is measurable for the old record appears. -/
theorem fourth_lower (hu : ∀ a, u a = 0 ∨ u a = 1)
    (h : γ^2 * (l - e₃ γ δ δ₀ K e₁) ≤ P.E (fun a => u a * (m a)^2)) :
    γ^4 * (2 * l - P.E u - 2 * e₃ γ δ δ₀ K e₁) ≤ P.E (fun a => (m a)^4) := by
  have htan : P.E (fun a => 2 * γ^2 * (u a * (m a)^2) - γ^4 * u a) ≤
      P.E (fun a => (m a)^4) := by
    apply P.mono
    intro a
    rcases hu a with hz | ho
    · rw [hz]
      simpa only [zero_mul, mul_zero, sub_zero] using (show 0 ≤ (m a)^4 by positivity)
    · rw [ho]
      linarith only [sq_nonneg ((m a)^2 - γ^2)]
  rw [P.sub, P.scale (2 * γ^2), P.scale (γ^4)] at htan
  linarith only [htan, mul_le_mul_of_nonneg_left h (sq_nonneg γ)]

/-- The weak coefficient in (22) survives the exact costs from Q8.3 and (23).
The far case does not require comparing the two predictors. -/
theorem fourth_bound (hg : 0 < γ) (hsmall : γ^2 ≤ 1 / 4)
    (hd : 0 ≤ δ) (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hl : l ≤ 1)
    (hu : ∀ a, u a = 0 ∨ u a = 1)
    (hEnt : P.E (fun a => (m a)^2) + P.E (fun a => (m a)^4) / 6 ≤
      2 * δ + (γ^2 + γ^4/6 + 2 * γ^6) * l)
    (hproj : P.E (fun a => (n a - m a)^2) =
        P.E (fun a => (n a)^2) - P.E (fun a => (m a)^2))
    (hn : P.E (fun a => (n a)^2) ≤ γ^2 * (l + e₁))
    (hgain : γ^2 * (l - 4 * δ₀ - 4 * K * γ^2) ≤ P.E (fun a => u a * (n a)^2)) :
    P.E (fun a => (m a)^2) ≤ γ^2 * l - γ^4 / 6 * (l - P.E u) + R₄ γ δ δ₀ K e₁ := by
  rcases le_total (γ^2 * l - γ^4) (P.E (fun a => (m a)^2)) with hnear | hfar
  · have hm := P.rough hg hsmall hl hEnt
    have hc := P.change_of_squares hg hl hproj hn hm hnear
    have hf := P.fourth_lower hu (P.occupied_transfer hu hgain hc)
    have htail := mul_le_mul_of_nonneg_left hl (show 0 ≤ γ^6 by positivity)
    unfold R₄
    linarith only [hEnt, hf, htail]
  · have hu' : 0 ≤ P.E u := by
      rw [← P.const 0]
      apply P.mono
      intro a
      rcases hu a with hz | ho <;> simp [*]
    have hr : 0 ≤ R₄ γ δ δ₀ K e₁ := by unfold R₄ e₃ e₂; positivity
    have hcost := mul_le_mul_of_nonneg_left (show l - P.E u ≤ 1 by linarith only [hl, hu'])
      (show 0 ≤ γ^4 by positivity)
    linarith only [hr, hcost, hfar, show 0 ≤ γ^4 by positivity]

end Law

section Joint

variable {ι Ω Θ D : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [Fintype Ω] [Fintype Θ]
  (P : Law Ω) (Q : Law Θ) (A : Ω → Data ι D) (B : Θ → ι → ℝ) (R : Rule ι D)

/-- A random row independent of the full sample and of the fresh noise. -/
def rows (ι : Type*) [Fintype ι] [Nonempty ι] :=
  (Law.uniform ι).prod (P.prod Q)

def OldMean (m : ι × Ω × Θ → ℝ) : Prop :=
  ∀ i, (P.prod Q).IsMean (fun w => (A w.1).old (B w.2))
    (fun w => (A w.1).X i) (fun w => m (i, w))

def RichMean (n : ι × Ω × Θ → ℝ) : Prop :=
  ∀ i, (P.prod Q).IsMean (fun w => (A w.1).richer i (B w.2))
    (fun w => (A w.1).X i) (fun w => n (i, w))

def used (z : ι × Ω × Θ) : ℝ := (A z.2.1).used R z.1

def share (A : Ω → Data ι D) (R : Rule ι D) := P.E (fun ω => (A ω).coverage R)

def density (A : Ω → Data ι D) := P.E (fun ω => (A ω).rate)

def risk (m : ι × Ω × Θ → ℝ) := (rows P Q ι).E (fun z => (m z)^2)

theorem average_used : (rows P Q ι).E (used (Θ := Θ) A R) = share P A R := by
  simp only [rows, Law.prodE, used, Law.const]
  rw [Law.swap]
  apply P.congr
  intro ω
  rw [Law.uniformE, Data.used_total, Data.coverage]

theorem projection (m n : ι × Ω × Θ → ℝ) (hm : OldMean P Q A B m)
    (hn : RichMean P Q A B n) :
    (rows P Q ι).E (fun z => (n z - m z)^2) = risk P Q n - risk P Q m := by
  simp only [risk, rows, Law.prodE (Law.uniform ι)]
  rw [← Law.sub]
  apply Law.congr
  intro i
  exact (P.prod Q).nested (hm i) (hn i) (fun _ _ h => congrArg Prod.fst h)

variable {P Q A B R} {K γ δ₀ : ℝ}

omit [Fintype ι] [Nonempty ι] in
/-- The conditional mean is tested against the row signal on the full sample,
before any expectation is taken over the data. -/
theorem payoff_test {n : ι × Ω × Θ → ℝ} (hn : RichMean P Q A B n)
    (h : ∀ ω, (A ω).Valid R K) (γ : ℝ) (i : ι) :
    (P.prod Q).E (fun w => (A w.1).payoff R γ i (B w.2)) ≤
    (P.prod Q).E (fun w => (A w.1).used R i * (n (i, w))^2) := by
  let Z := fun w : Ω × Θ => (A w.1).rowSignal R i (B w.2)
  have ht := (hn i).test Z (fun w w' heq => Data.signal_known (h w.1) (h w'.1) heq)
  change (P.prod Q).E (fun w => 2 * γ * ((A w.1).X i * Z w) - γ^2 * (Z w)^2) ≤ _
  rw [Law.sub, Law.scale (P.prod Q) (2 * γ), ← ht, ← Law.scale, ← Law.sub]
  apply Law.mono
  intro w
  by_cases hi : i ∈ (A w.1).occupied R
  · simp only [Data.used, hi, ite_true, one_mul]
    linarith only [sq_nonneg (n (i,w) - γ * Z w)]
  · have hz : Z w = 0 := Data.outside_zero hi _
    simp [hz, Data.used, hi]

theorem payoff_average {n : ι × Ω × Θ → ℝ} (hn : RichMean P Q A B n)
    (hB : Noise Q B γ) (h : ∀ ω, (A ω).Valid R K)
    (hK : 0 ≤ K) (hcost : P.E (fun ω => (A ω).penalty R) ≤ δ₀) :
    γ^2 * (density P A - 4 * δ₀ - 4 * K * γ^2) ≤
      (rows P Q ι).E (fun z => used A R z * (n z)^2) := by
  have h₁ := P.mono (fun ω => Data.gain (h ω) hB hK)
  rw [Law.scale P (γ^2), Law.sub P, Law.sub P, Law.scale P 4, Law.const P,
    Law.swap P (Law.uniform ι)] at h₁
  have h₂ := (Law.uniform ι).mono (payoff_test hn h γ)
  simp only [Law.prodE P] at h₂
  rw [rows, Law.prodE]
  simp only [used, Law.prodE P]
  refine le_trans ?_ (h₁.trans h₂)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg γ)
  unfold density
  linarith only [hcost]

/-- The main implication (22). Its two numerical premises are the explicit
quartic budget from (7), (10), and the enriched risk bound (23).
The x and y samples, masks, and rule are otherwise arbitrary. -/
theorem eq22_of_budget {m n : ι × Ω × Θ → ℝ} {δ e₁ : ℝ}
    (hg : 0 < γ) (hsmall : γ^2 ≤ 1 / 4) (hd : 0 ≤ δ)
    (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hB : Noise Q B γ)
    (h : ∀ ω, (A ω).Valid R K) (hcost : P.E (fun ω => (A ω).penalty R) ≤ δ₀)
    (hm : OldMean P Q A B m) (hn : RichMean P Q A B n)
    (hEnt : risk P Q m + (rows P Q ι).E (fun z => (m z)^4) / 6 ≤
      2 * δ + (γ^2 + γ^4/6 + 2 * γ^6) * density P A)
    (hRisk : risk P Q n ≤ γ^2 * (density P A + e₁)) :
    risk P Q m ≤ γ^2 * density P A - γ^4 / 6 * (density P A - share P A R)
      + R₄ γ δ δ₀ K e₁ := by
  have hu : ∀ z : ι × Ω × Θ, used A R z = 0 ∨ used A R z = 1 := by
    intro z
    unfold used Data.used
    split <;> simp
  have hl : density P A ≤ 1 := by
    rw [← P.const 1]
    exact P.mono (fun ω => (A ω).rate_le_one)
  rw [← average_used P Q A R]
  exact (rows P Q ι).fourth_bound hg hsmall hd hd₀ hK hl hu hEnt
    (projection P Q A B m n hm hn) hRisk (payoff_average hn hB h hK hcost)

end Joint


section Entropy

/-- Twice the binary entropy deficit in nats, equal to 2 (ln 2) d₂(x). -/
def loss (x : ℝ) := 2 * (Real.log 2 - Real.binEntropy ((1 - x) / 2))

private def rem (x : ℝ) := loss x - (x^2 + x^4 / 6)

private def slope (x : ℝ) := Real.log (1 + x) - Real.log (1 - x) - (2*x + 2*x^3/3)

private theorem rem_zero : rem 0 = 0 := by
  simp [rem, loss, one_div]

private theorem slope_zero : slope 0 = 0 := by simp [slope]

private theorem rem_cont : Continuous rem := by unfold rem loss; fun_prop

private theorem rem_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt rem (slope x) x := by
  have h₀ : (1 - x) / 2 ≠ 0 := by linarith
  have h₁ : (1 - x) / 2 ≠ 1 := by linarith
  have hb := (Real.differentiableAt_binEntropy h₀ h₁).hasDerivAt
  rw [Real.deriv_binEntropy, show 1 - (1 - x) / 2 = (1 + x) / 2 by ring,
      Real.log_div (by linarith : 1 + x ≠ 0) two_ne_zero,
      Real.log_div (by linarith : 1 - x ≠ 0) two_ne_zero] at hb
  have hi := hasDerivAt_id' x
  have hd := hb.comp x ((hi.const_sub 1).div_const 2)
  have hr := ((hd.const_sub (Real.log 2)).const_mul 2).sub
    ((hi.pow 2).add ((hi.pow 4).div_const 6))
  unfold rem loss slope
  convert hr using 1
  · rfl
  norm_num
  ring

private theorem slope_deriv {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt slope (2*x^4 / ((1-x)*(1+x))) x := by
  have hp : 1 + x ≠ 0 := by linarith
  have hm : 1 - x ≠ 0 := by linarith
  have hi := hasDerivAt_id' x
  have hd := (((hi.const_add 1).log hp).sub ((hi.const_sub 1).log hm)).sub
    ((hi.const_mul 2).add (((hi.pow 3).const_mul 2).div_const 3))
  unfold slope
  convert hd using 1
  norm_num
  field_simp
  ring

private theorem incr {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hc : ContinuousOn f (Set.Icc 0 x))
    (hd : ∀ u, 0 < u → u < x → HasDerivAt f (f' u) u)
    (hp : ∀ u, 0 < u → u < x → 0 ≤ f' u) :
    f 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hc (f' := f')
    · rw [interior_Icc]
      exact fun u hu => (hd u hu.1 hu.2).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun u hu => hp u hu.1 hu.2
  exact hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx

private theorem slope_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : 0 ≤ slope x := by
  rw [← slope_zero]
  apply incr (f' := fun u => 2*u^4 / ((1-u)*(1+u))) hx
  · exact fun u hu => (slope_deriv hu.1 (hu.2.trans_lt hx')).continuousAt.continuousWithinAt
  · exact fun u hu hu' => slope_deriv hu.le (hu'.trans hx')
  · intro u hu hu'
    have hm : 0 < 1-u := by linarith
    positivity

private theorem slope_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    slope x ≤ 12*x^5 := by
  have h : (fun u : ℝ => 12*u^5 - slope u) 0 ≤ (fun u : ℝ => 12*u^5 - slope u) x := by
    apply incr (f := fun u => 12*u^5 - slope u) (f' := fun u => 60*u^4 - 2*u^4 / ((1-u)*(1+u))) hx
    · apply ContinuousOn.sub (by fun_prop)
      exact fun u hu =>
        (slope_deriv hu.1 (hu.2.trans_lt (by linarith : x < 1))).continuousAt.continuousWithinAt
    · intro u hu hu'
      have hd := (((hasDerivAt_id' u).pow 5).const_mul 12).sub
        (slope_deriv hu.le (by linarith : u < 1))
      convert hd using 1
      norm_num
      ring
    · intro u hu hu'
      have hd : 1/2 ≤ (1-u)*(1+u) := by nlinarith
      rw [sub_nonneg, div_le_iff₀ (by linarith : 0 < (1-u)*(1+u))]
      have hb := mul_le_mul_of_nonneg_left hd (show 0 ≤ 60*u^4 by positivity)
      linarith only [hb, show 0 ≤ u^4 by positivity]
  simpa [slope_zero] using h

private theorem loss_lower_pos {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x^2 + x^4 / 6 ≤ loss x := by
  rw [← sub_nonneg]
  change 0 ≤ rem x
  rw [← rem_zero]
  exact incr (f' := slope) hx rem_cont.continuousOn
    (fun _ hu hu' => rem_deriv hu.le (hu'.trans_le hx'))
    (fun _ hu hu' => slope_nonneg hu.le (hu'.trans_le hx'))

/-- The lower quartic bound also holds at both deterministic endpoints. -/
theorem loss_lower {x : ℝ} (hx : |x| ≤ 1) : x^2 + x^4 / 6 ≤ loss x := by
  rcases le_total 0 x with hp | hn
  · exact loss_lower_pos hp ((le_abs_self x).trans hx)
  have h := loss_lower_pos (neg_nonneg.mpr hn) ((neg_le_abs x).trans hx)
  have he : loss (-x) = loss x := by
    unfold loss
    rw [show (1 - -x) / 2 = 1 - (1 - x) / 2 by ring, Real.binEntropy_one_sub]
  rw [he] at h
  linarith only [h]

theorem loss_upper {γ : ℝ} (hg : 0 ≤ γ) (hsmall : γ^2 ≤ 1/4) :
    loss γ ≤ γ^2 + γ^4 / 6 + 2 * γ^6 := by
  have hhalf : γ ≤ 1/2 := by nlinarith
  have h : (fun u : ℝ => 2*u^6 - rem u) 0 ≤ (fun u : ℝ => 2*u^6 - rem u) γ := by
    apply incr (f := fun u => 2*u^6 - rem u) (f' := fun u => 12*u^5 - slope u) hg
    · exact ((show Continuous (fun u : ℝ => 2*u^6) by fun_prop).sub rem_cont).continuousOn
    · intro u hu hu'
      have hd := (((hasDerivAt_id' u).pow 6).const_mul 2).sub
        (rem_deriv hu.le (by linarith : u < 1))
      convert hd using 1
      norm_num
      ring
    · exact fun _ hu hu' => sub_nonneg.mpr (slope_le hu.le (hu'.le.trans hhalf))
  dsimp only at h
  rw [rem_zero, rem] at h
  linarith only [h]

end Entropy

section Budget
variable {α D : Type*} [Fintype α] {P : Law α} {X m : α → ℝ} {rec : α → D}

theorem Law.IsMean.bounded (hm : P.IsMean rec X m) (hX : ∀ a, (X a)^2 = 1)
    {a : α} (ha : 0 < P.p a) : |m a| ≤ 1 := by
  by_contra! h
  have hm2 : 1 < (m a)^2 := by nlinarith [sq_abs (m a)]
  have hstrict (b : α) : X b * m a < m a * m a := by
    nlinarith [hX b, sq_nonneg (X b - m a)]
  let f := fun b => if m b = m a then m a else 0
  have ht := hm.test f (fun b c hbc => by unfold f; rw [hm.known b c hbc])
  refine (ne_of_lt ?_) ht.symm
  apply sum_lt_sum
  · intro b _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg b)
    by_cases hb : m b = m a
    · simpa [f, hb] using (hstrict b).le
    · simp [f, hb]
  · exact ⟨a, mem_univ _, mul_lt_mul_of_pos_left (by simpa [f] using hstrict a) ha⟩

theorem Law.IsMean.loss_bound (hm : P.IsMean rec X m) (hX : ∀ a, (X a)^2 = 1) :
    P.E (fun a => (m a)^2 + (m a)^4 / 6) ≤ P.E (fun a => loss (m a)) := by
  apply sum_le_sum
  intro a _
  rcases (P.nonneg a).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (loss_lower (hm.bounded hX h)) h.le
end Budget

/-- The error appearing in (23). -/
def e₁ (γ δ ρ : ℝ) :=
  (4 * ρ + (1 + 2 * ρ) * γ^2 + 2 * δ / γ^2) / (1 - 2 * ρ)

theorem log_two_le : Real.log 2 ≤ 1 := by
  simpa only [show (2:ℝ)-1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)

/-- The second inequality of (23), with the exact coefficient. -/
theorem enrich_bound {γ δ ρ l M : ℝ} (hg : 0 < γ) (hsmall : γ^2 ≤ 1/4)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ) (hr' : 2*ρ < 1) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hcut : (1 - 2*ρ) * M ≤ 2 * Real.log 2 * δ + loss γ * (l + 2*ρ)) :
    M ≤ γ^2 * (l + e₁ γ δ ρ) := by
  have hu : loss γ ≤ γ^2 + γ^4 := by
    have hs := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ γ^4 by positivity)
    linarith only [loss_upper hg.le hsmall, hs, show 0 ≤ γ^4 by positivity]
  have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ l + 2*ρ by positivity)
  have h₂ := mul_le_mul_of_nonneg_right log_two_le hd
  have h₃ := mul_le_mul_of_nonneg_left hl' (show 0 ≤ γ^4 + 2*ρ*γ^2 by positivity)
  have hp : 0 < 1 - 2*ρ := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold e₁
  rw [mul_left_comm, mul_add (1 - 2*ρ), mul_div_cancel₀ _ hp.ne', mul_add,
    mul_add (γ^2) (_ + _), mul_div_cancel₀ _ (pow_ne_zero 2 hg.ne')]
  linarith only [hcut, h₁, h₂, h₃]

section Result
variable {ι Ω Θ D : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [Fintype Ω] [Fintype Θ]
  {P : Law Ω} {Q : Law Θ} {A : Ω → Data ι D} {B : Θ → ι → ℝ} {R : Rule ι D}
  {γ δ ρ δ₀ K : ℝ} {m n : ι × Ω × Θ → ℝ}

omit [DecidableEq ι] in
theorem density_bounds (P : Law Ω) (A : Ω → Data ι D) :
    0 ≤ density P A ∧ density P A ≤ 1 := by
  constructor
  · rw [← P.const 0]
    apply P.mono
    intro ω
    unfold Data.rate
    positivity
  · rw [← P.const 1]
    exact P.mono fun ω => (A ω).rate_le_one

/-- Equation (10), with the nonpositive V correction discarded, implies the
fourth-order budget. The conditional means may even be unbounded on null atoms. -/
theorem quartic_budget (hg : 0 < γ) (hsmall : γ^2 ≤ 1/4) (hd : 0 ≤ δ)
    (hm : OldMean P Q A B m)
    (h10 : (rows P Q ι).E (fun z => loss (m z)) ≤
      2 * Real.log 2 * δ + loss γ * density P A) :
    risk P Q m + (rows P Q ι).E (fun z => (m z)^4) / 6 ≤
      2 * δ + (γ^2 + γ^4/6 + 2 * γ^6) * density P A := by
  have hlow : (rows P Q ι).E (fun z => (m z)^2 + (m z)^4 / 6) ≤
      (rows P Q ι).E (fun z => loss (m z)) := by
    simp only [rows, Law.prodE (Law.uniform ι)]
    exact (Law.uniform ι).mono fun i =>
      (hm i).loss_bound (fun w => (A w.1).xSign i)
  rw [Law.add, Law.div] at hlow
  refine hlow.trans (h10.trans (add_le_add ?_ ?_))
  · linarith only [mul_le_mul_of_nonneg_right log_two_le hd]
  · exact mul_le_mul_of_nonneg_right (loss_upper hg.le hsmall) (density_bounds P A).1

/-- Q9, equation (22), on arbitrary finite probability spaces.
The remaining input inequalities from the manuscript are (21), the upper
bound in (10), and the entropy secant (first inequality of (23)). The tests
defining the two conditional means refer to their actual separate records.
Only the noise on columns outside T has been resampled. -/
theorem eq22 (hg : 0 < γ) (hsmall : γ^2 ≤ 1/4)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ) (hr' : 2*ρ < 1)
    (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hB : Noise Q B γ)
    (h : ∀ ω, (A ω).Valid R K) (h21 : P.E (fun ω => (A ω).penalty R) ≤ δ₀)
    (hm : OldMean P Q A B m) (hn : RichMean P Q A B n)
    (h10 : (rows P Q ι).E (fun z => loss (m z)) ≤
      2 * Real.log 2 * δ + loss γ * density P A)
    (h23 : (1 - 2*ρ) * risk P Q n ≤
      2 * Real.log 2 * δ + loss γ * (density P A + 2*ρ)) :
    risk P Q m ≤ γ^2 * density P A - γ^4 / 6 * (density P A - share P A R)
      + R₄ γ δ δ₀ K (e₁ γ δ ρ) :=
  eq22_of_budget hg hsmall hd hd₀ hK hB h h21 hm hn (quartic_budget hg hsmall hd hm h10)
    (enrich_bound hg hsmall hd hr hr' (density_bounds P A).1 (density_bounds P A).2 h23)

end Result

#print axioms eq22

namespace Pick
variable {ι : Type*} [DecidableEq ι] (p : Pick ι)

def good : Finset ι := p.keep.image p.row

private theorem completion_exists :
    ∃ π : Equiv.Perm ι, ∀ i ∈ p.good, π i ∈ p.keep ∧ p.row (π i) = i := by
  have hex : ∀ i : ↥p.good, ∃ j ∈ p.keep, p.row j = i.val :=
    fun i => mem_image.mp i.property
  let f : ↥p.good → ι := fun i => Classical.choose (hex i)
  have hf (i : ↥p.good) : f i ∈ p.keep ∧ p.row (f i) = i.val := Classical.choose_spec (hex i)
  have hinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    rw [← (hf i).2, ← (hf j).2, h]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hinj
  refine ⟨π, ?_⟩
  intro i hi
  have h : π i = f ⟨i, hi⟩ := hπ ⟨i, hi⟩
  rw [h]
  exact hf ⟨i, hi⟩

/-- The completion depends only on the partial matching, hence only on Z. -/
def complete : Equiv.Perm ι := Classical.choose p.completion_exists

theorem matched (i : ι) (hi : i ∈ p.good) :
    p.complete i ∈ p.keep ∧ p.row (p.complete i) = i :=
  Classical.choose_spec p.completion_exists i hi

def polarity (i : ι) := if i ∈ p.good then p.sign (p.complete i) else 1

end Pick

namespace Data
variable {ι D : Type*} [DecidableEq ι] (a : Data ι D) (R : Rule ι D)

theorem match_valid {K : ℝ} (h : a.Valid R K) (i : ι) (hi : i ∈ (R a.view).good) :
    i ∉ a.S ∧ (R a.view).complete i ∉ a.T := by
  obtain ⟨hj, he⟩ := (R a.view).matched i hi
  exact ⟨he ▸ h.unpinned _ hj, h.unread _ hj⟩

theorem polarity_sign {K : ℝ} (h : a.Valid R K) (i : ι) : ((R a.view).polarity i)^2 = 1 := by
  unfold Pick.polarity
  split
  · next hi => exact h.signs _ ((R a.view).matched i hi).1
  · norm_num

def finalMistake (i : ι) :=
  err (a.X i) ((R a.view).polarity i * a.Y ((R a.view).complete i))

theorem final_mistakes :
    (∑ i ∈ (R a.view).good, a.finalMistake R i) ≤
      ∑ j ∈ (R a.view).keep, a.mistake R j := by
  calc
    _ = ∑ j ∈ (R a.view).good.image (R a.view).complete, a.mistake R j := by
      rw [sum_image (R a.view).complete.injective.injOn]
      apply sum_congr rfl
      intro i hi
      rw [mistake, ((R a.view).matched i hi).2, signedY, finalMistake, Pick.polarity]
      simp only [hi, ite_true]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => err_nonneg ..)
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact ((R a.view).matched i hi).1

variable [Fintype ι]

def finalPenalty := ((((R a.view).goodᶜ).card : ℝ) +
  ∑ i ∈ (R a.view).good, a.finalMistake R i) / Fintype.card ι

theorem final_penalty_le [Nonempty ι] (hJ : a.J = univ) :
    a.finalPenalty R ≤ a.penalty R + (1 - a.coverage R) := by
  have hcov : a.occupied R = (R a.view).good := by
    simp [occupied, cols, hJ, Pick.good]
  have hd : ((R a.view).keep.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
  rw [finalPenalty, card_compl, Nat.cast_sub (card_le_univ _), penalty, cost, coverage, hcov]
  have hpos := card_pos_real ι
  apply (div_le_iff₀ hpos).mpr
  rw [add_mul, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne']
  linarith only [hd, final_mistakes a R]

end Data

section Completion
variable {ι Ω Θ D : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [Fintype Ω] [Fintype Θ]

/-- A normalized score at a fixed choice of the column mask. -/
structure Estimates (P : Law Ω) (Q : Law Θ) (A : Ω → Data ι D)
    (B : Θ → ι → ℝ) (γ δ ρ β : ℝ) where
  score : ℝ
  m : ι × Ω × Θ → ℝ
  n : ι × Ω × Θ → ℝ
  old : OldMean P Q A B m
  rich : RichMean P Q A B n
  h9 : score ≤ (1 + β) * risk P Q m
  h10 : (rows P Q ι).E (fun z => loss (m z)) ≤
    2 * Real.log 2 * δ + loss γ * density P A
  h23 : (1 - 2*ρ) * risk P Q n ≤
    2 * Real.log 2 * δ + loss γ * (density P A + 2*ρ)

variable {P : Law Ω} {Q : Law Θ} {A : Ω → Data ι D}
  {B : Θ → ι → ℝ} {R : Rule ι D} {γ δ ρ δ₀ K β : ℝ}

def remask (A : Ω → Data ι D) (J : Ω → Finset ι) : Ω → Data ι D :=
  fun ω => { A ω with J := J ω }

theorem Estimates.bound (E : Estimates P Q A B γ δ ρ β)
    (hg : 0 < γ) (hsmall : γ^2 ≤ 1/4)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ) (hr' : 2*ρ < 1)
    (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hB : Noise Q B γ)
    (h : ∀ ω, (A ω).Valid R K) (h21 : P.E (fun ω => (A ω).penalty R) ≤ δ₀) :
    risk P Q E.m ≤ γ^2 * density P A - γ^4 / 6 * (density P A - share P A R)
      + R₄ γ δ δ₀ K (e₁ γ δ ρ) :=
  eq22 hg hsmall hd hr hr' hd₀ hK hB h h21 E.old E.rich E.h10 E.h23

theorem Estimates.endpoint (E : Estimates P Q A B γ δ ρ β)
    (hg : 0 < γ) (hsmall : γ^2 ≤ 1/4)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ) (hr' : 2*ρ < 1)
    (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hB : Noise Q B γ)
    (h : ∀ ω, (A ω).Valid R K) (h21 : P.E (fun ω => (A ω).penalty R) ≤ δ₀)
    (hb : 0 ≤ β) (hb' : β ≤ 1) :
    E.score ≤ γ^2 * density P A + β * γ^2 + 2 * R₄ γ δ δ₀ K (e₁ γ δ ρ) := by
  have hbound := E.bound hg hsmall hd hr hr' hd₀ hK hB h h21
  have hle : share P A R ≤ density P A :=
    P.mono fun ω => Data.coverage_le_rate (A ω) R
  have hu : risk P Q E.m ≤ γ^2 * density P A + R₄ γ δ δ₀ K (e₁ γ δ ρ) := by
    have hn := mul_nonneg (show 0 ≤ γ^4 / 6 by positivity) (sub_nonneg.mpr hle)
    linarith only [hbound, hn]
  have hp : 0 ≤ R₄ γ δ δ₀ K (e₁ γ δ ρ) := by unfold R₄ e₃ e₂; positivity
  have hl := mul_le_mul_of_nonneg_left (density_bounds P A).2
    (show 0 ≤ β * γ^2 by positivity)
  refine E.h9.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_)
  linarith only [hl, mul_le_mul_of_nonneg_right hb' hp]

/-- The interpolation, written at r₀ = 1/3 and r₁ = 2/3, recovers a full-mask
risk lower bound. No division by the unknown full-mask score is needed. -/
theorem full_lower {L L₀ L₁ Lall l M r : ℝ}
    (hb : 0 ≤ β) (hr : 0 ≤ r)
    (h15 : γ^2 * (1 + l) / 3 - β * γ^2 ≤ L)
    (h25 : 3*L ≤ L₀ + L₁ + Lall)
    (hz : L₀ ≤ β * γ^2 + 2*r)
    (ho : L₁ ≤ γ^2 * l + β * γ^2 + 2*r)
    (h9 : Lall ≤ (1+β) * M) :
    γ^2 - 7 * (β * γ^2) - 6*r ≤ M := by
  apply (mul_le_mul_iff_right₀ (show 0 < 1 + β by positivity)).mp
  linarith only [h15, h25, hz, ho, h9, hr, mul_nonneg hb hr,
    show 0 ≤ β * γ^2 by positivity, show 0 ≤ β^2 * γ^2 by positivity]

def η (γ δ δ₀ K ρ β : ℝ) := δ₀ + 42 * (β * γ^2 + R₄ γ δ δ₀ K (e₁ γ δ ρ)) / γ^4

/-- Equation (26). The full, empty and special masks refer to the same data
and the same matching rule. The special mask can depend on the public flags.
The permutation, its signs and its good rows are functions of Z alone. -/
theorem eq26 (hg : 0 < γ) (hsmall : γ^2 ≤ 1/4)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ) (hr' : 2*ρ < 1)
    (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hB : Noise Q B γ)
    (h : ∀ ω, (A ω).Valid R K) (h21 : P.E (fun ω => (A ω).penalty R) ≤ δ₀)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hJ : ∀ ω, (A ω).J = univ)
    (J₁ : Ω → Finset ι) (L : ℝ)
    (z : Estimates P Q (remask A (fun _ => ∅)) B γ δ ρ β)
    (o : Estimates P Q (remask A J₁) B γ δ ρ β)
    (f : Estimates P Q A B γ δ ρ β)
    (h15 : γ^2 * (1 + density P (remask A J₁)) / 3 - β * γ^2 ≤ L)
    (h25 : 3*L ≤ z.score + o.score + f.score) :
    P.E (fun ω => (A ω).finalPenalty R) ≤ η γ δ δ₀ K ρ β ∧
    (∀ ω i, ((R (A ω).view).polarity i)^2 = 1) ∧
    ∀ ω i, i ∈ (R (A ω).view).good →
      i ∉ (A ω).S ∧ (R (A ω).view).complete i ∉ (A ω).T := by
  refine ⟨?_, fun ω => Data.polarity_sign (A ω) R (h ω),
    fun ω => Data.match_valid (A ω) R (h ω)⟩
  have hzero : density P (remask A (fun _ => ∅)) = 0 := by
    simp [density, remask, Data.rate]
  have hone : density P A = 1 := by
    have hc := (Data.card_pos_real ι).ne'
    simp [density, Data.rate, hJ, hc]
  have hre (J : Ω → Finset ι) (ω : Ω) : (remask A J ω).Valid R K :=
    ⟨(h ω).unread, (h ω).unpinned, (h ω).signs, (h ω).cap⟩
  have hz := z.endpoint hg hsmall hd hr hr' hd₀ hK hB (R := R) (hre _) h21 hb hb'
  rw [hzero, mul_zero, zero_add] at hz
  have ho := o.endpoint hg hsmall hd hr hr' hd₀ hK hB (R := R) (hre _) h21 hb hb'
  have hpos : 0 ≤ R₄ γ δ δ₀ K (e₁ γ δ ρ) := by unfold R₄ e₃ e₂; positivity
  have hfull := full_lower hb hpos h15 h25 hz ho f.h9
  have hupper := f.bound hg hsmall hd hr hr' hd₀ hK hB h h21
  rw [hone, mul_one] at hupper
  have hmissing : 1 - share P A R ≤
      42 * (β * γ^2 + R₄ γ δ δ₀ K (e₁ γ δ ρ)) / γ^4 := by
    apply (le_div_iff₀ (show 0 < γ^4 by positivity)).mpr
    linarith only [hfull, hupper]
  have hlast := P.mono (fun ω => Data.final_penalty_le (A ω) R (hJ ω))
  rw [Law.add, Law.sub, Law.const] at hlast
  exact hlast.trans (add_le_add h21 hmissing)

end Completion

#print axioms eq26


/-! ## Q10. The weighted estimate on the actual mask -/

namespace Data
variable {ι D Θ : Type*} [DecidableEq ι] (a : Data ι D) (R : Rule ι D)

def active (j : ι) : ℝ := if j ∈ a.J then 1 else 0

def alive (i : ι) := a.active ((R a.view).complete i)

def bad (i : ι) : ℝ :=
  if i ∈ (R a.view).good then a.finalMistake R i else 1

/-- This is W from Q10, including both the good-row and the J restrictions. -/
def chosen (i : ι) (b : ι → ℝ) : ℝ :=
  if i ∈ (R a.view).good then
    (R a.view).polarity i * masked a.J (a.visible b) ((R a.view).complete i)
  else 0

variable {a R} {K γ : ℝ}

theorem chosen_pinned (h : a.Valid R K) {i : ι} (hi : i ∈ a.S) (b : ι → ℝ) :
    a.chosen R i b = 0 := by
  have hbad : i ∉ (R a.view).good := fun hg => (match_valid a R h i hg).1 hi
  simp [chosen, hbad]

theorem chosen_known {a' : Data ι D} (h : a.Valid R K) (h' : a'.Valid R K)
    {i : ι} {b b' : ι → ℝ} (heq : a.richer i b = a'.richer i b') :
    a.chosen R i b = a'.chosen R i b' := by
  simp only [richer, old, Prod.mk.injEq] at heq
  obtain ⟨⟨hf, _, hv⟩, hs, ht, hx, hv₀⟩ := heq
  by_cases hi : i ∈ a.S
  · rw [chosen_pinned h hi, chosen_pinned h' (hs ▸ hi)]
  have hi' : i ∉ a'.S := hs ▸ hi
  rw [erase_eq_of_notMem hi, erase_eq_of_notMem hi'] at hx
  have hz : a.view = a'.view := by
    simp only [view, Prod.mk.injEq]
    exact ⟨hf, hs, ht, hx, hv₀⟩
  rw [chosen, chosen, hz, hv]

theorem chosen_sq (h : a.Valid R K) (i : ι) (b : ι → ℝ) (hb : ∀ j, (b j)^2 = 1) :
    (a.chosen R i b)^2 ≤ a.alive R i := by
  by_cases hi : i ∈ (R a.view).good
  · have ht := (match_valid a R h i hi).2
    by_cases hj : (R a.view).complete i ∈ a.J
    · simp [chosen, hi, masked, hj, visible, ht, mul_pow, polarity_sign a R h, a.ySign, hb,
        alive, active]
    · simp [chosen, hi, masked, hj, alive, active]
  · unfold alive active
    split <;> simp [chosen, hi]

theorem chosen_cross [Fintype Θ] {Q : Law Θ} {B : Θ → ι → ℝ}
    (h : a.Valid R K) (hB : Noise Q B γ) (hg : 0 < γ) (i : ι) :
    γ * (a.alive R i - 2 * a.bad R i) ≤ Q.E (fun t => a.X i * a.chosen R i (B t)) := by
  by_cases hi : i ∈ (R a.view).good
  · have ht := (match_valid a R h i hi).2
    by_cases hj : (R a.view).complete i ∈ a.J
    · have hs : ((R a.view).polarity i * a.Y ((R a.view).complete i))^2 = 1 := by
        rw [mul_pow, polarity_sign a R h, a.ySign, one_mul]
      simp only [chosen, hi, masked, hj, visible, ht, ite_true, ite_false, alive, active,
        bad, finalMistake]
      rw [Q.scale, Q.scale, Q.scale, hB.first, ← sign_product (a.xSign i) hs]
      exact le_of_eq (by ring)
    · have he : 0 ≤ a.finalMistake R i := err_nonneg ..
      simp only [chosen, hi, masked, hj, ite_true, ite_false, mul_zero, Law.const,
        alive, active, bad]
      exact mul_nonpos_of_nonneg_of_nonpos hg.le (by linarith only [he])
  · simp only [chosen, hi, ite_false, mul_zero, Law.const, bad, alive, active]
    apply mul_nonpos_of_nonneg_of_nonpos hg.le
    split <;> norm_num

variable [Fintype ι] [Nonempty ι]

theorem alive_avg (a : Data ι D) (R : Rule ι D) :
    (Law.uniform ι).E (a.alive R) = a.rate := by
  rw [Law.uniformE, rate]
  unfold alive
  rw [Equiv.sum_comp (R a.view).complete a.active]
  simp [active]

theorem bad_avg (a : Data ι D) (R : Rule ι D) :
    (Law.uniform ι).E (a.bad R) = a.finalPenalty R := by
  rw [Law.uniformE, finalPenalty]
  have hb (i : ι) : a.bad R i =
      (if i ∈ (R a.view).goodᶜ then 1 else 0) +
      (if i ∈ (R a.view).good then a.finalMistake R i else 0) := by
    by_cases hi : i ∈ (R a.view).good <;> simp [hi, bad]
  simp only [hb, sum_add_distrib, sum_ite_mem, univ_inter]
  simp

end Data

def e₄ (e₁ error : ℝ) := Real.sqrt (e₁ + 4 * error) * (1 + Real.sqrt (1 + e₁))

namespace Law
variable {α D D' : Type*} [Fintype α] {P : Law α}
  {m n X : α → ℝ} {old : α → D} {rich : α → D'}

/-- Conditional Jensen with a weight known in the poorer record. -/
theorem IsMean.weighted (hm : P.IsMean old X m) (hn : P.IsMean rich X n)
    (hrefine : ∀ a b, rich a = rich b → old a = old b)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hw' : ∀ a b, old a = old b → w a = w b) :
    P.E (fun a => w a * (m a)^2) ≤ P.E (fun a => w a * (n a)^2) := by
  have hwm (a b : α) (h : old a = old b) : w a * m a = w b * m b :=
    congrArg₂ (· * ·) (hw' a b h) (hm.known a b h)
  have hc : P.E (fun a => n a * (w a * m a)) = P.E (fun a => w a * (m a)^2) := by
    rw [hn.test (fun a => w a * m a) (fun a b h => hwm a b (hrefine a b h)),
        ← hm.test (fun a => w a * m a) hwm]
    exact P.congr (fun a => by ring)
  have hle : P.E (fun a => 2 * (n a * (w a * m a)) - w a * (m a)^2) ≤
      P.E (fun a => w a * (n a)^2) := by
    apply P.mono
    intro a
    linarith only [mul_nonneg (hw a) (sq_nonneg (n a - m a))]
  rw [P.sub, P.scale 2, hc] at hle
  linarith only [hle]

theorem approximate_signal {W : α → ℝ} {γ e l error : ℝ} (hg : 0 < γ) (hl : l ≤ 1)
    (hn : P.E (fun a => (n a)^2) ≤ γ^2 * (l + e))
    (hc : γ * (l - 2 * error) ≤ P.E (fun a => n a * W a))
    (hw : P.E (fun a => (W a)^2) ≤ l) :
    P.E (fun a => |(n a)^2 - (γ * W a)^2|) ≤ γ^2 * e₄ e error := by
  have hc' := mul_le_mul_of_nonneg_left hc hg.le
  have hw' := mul_le_mul_of_nonneg_left hw (sq_nonneg γ)
  have hd : P.E (fun a => (n a - γ * W a)^2) ≤ γ^2 * (e + 4 * error) := by
    calc
      _ = P.E (fun a => (n a)^2 - 2 * γ * (n a * W a) + γ^2 * (W a)^2) :=
        P.congr (fun _ => by ring)
      _ ≤ _ := by
        rw [P.add, P.sub, P.scale (2 * γ), P.scale (γ^2)]
        linarith only [hn, hc', hw']
  have hn' := hn.trans (mul_le_mul_of_nonneg_left (add_le_add_left hl _) (sq_nonneg γ))
  have hb : P.E (fun a => (γ * W a)^2) ≤ γ^2 * 1 := by
    simp only [mul_pow, P.scale (γ^2)]
    exact hw'.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg γ))
  simpa only [e₄, Real.sqrt_one, add_comm (Real.sqrt (1+e)) 1] using
    (P.cs_squares hg hd hn' hb)

theorem weighted_upper {W v w : α → ℝ} {γ e error : ℝ}
    (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1) (hs : ∀ a, (W a)^2 ≤ v a)
    (hd : P.E (fun a => |(n a)^2 - (γ * W a)^2|) ≤ γ^2 * e₄ e error) :
    P.E (fun a => w a * (n a)^2) ≤ γ^2 * P.E (fun a => w a * v a) + γ^2 * e₄ e error := by
  calc
    _ ≤ P.E (fun a => γ^2 * (w a * v a) + |(n a)^2 - (γ * W a)^2|) := by
      apply P.mono
      intro a
      have h := mul_le_mul_of_nonneg_left (hs a) (mul_nonneg (sq_nonneg γ) (hw a).1)
      have h₁ := mul_le_mul_of_nonneg_left (le_abs_self ((n a)^2 - (γ * W a)^2)) (hw a).1
      have h₂ := mul_le_of_le_one_left (abs_nonneg ((n a)^2 - (γ * W a)^2)) (hw a).2
      linarith only [h, h₁, h₂]
    _ ≤ _ := by rw [P.add, P.scale (γ^2)]; exact add_le_add le_rfl hd

end Law

section Weighted
variable {ι Ω Θ D : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [Fintype Ω] [Fintype Θ]
  (P : Law Ω) (Q : Law Θ) (A : Ω → Data ι D) (B : Θ → ι → ℝ) (R : Rule ι D)

def W (z : ι × Ω × Θ) := (A z.2.1).chosen R z.1 (B z.2.2)

def survival (z : ι × Ω × Θ) := (A z.2.1).alive R z.1

def flag (w : D → ι → ℝ) (z : ι × Ω × Θ) := w (A z.2.1).F z.1

def tagged (w r : D → ι → ℝ) : ℝ :=
  P.E (fun ω => (Law.uniform ι).E
    (fun i => w (A ω).F i * r (A ω).F ((R (A ω).view).complete i)))

/-- The actual mask is sampled at the public rates r after conditioning on Z.
No conditional independence among its different columns is needed here. -/
def MaskRates (r : D → ι → ℝ) : Prop :=
  ∀ j, P.IsMean (fun ω => (A ω).view) (fun ω => (A ω).active j)
    (fun ω => r (A ω).F j)

theorem survival_avg : (rows P Q ι).E (survival A R) = density P A := by
  simp only [rows, Law.prodE, survival, Law.const]
  rw [Law.swap]
  exact P.congr (fun ω => Data.alive_avg (A ω) R)

theorem tagged_avg (w r : D → ι → ℝ) (hRate : MaskRates P A r) :
    (rows P Q ι).E (fun z => flag A w z * survival A R z) = tagged P A R w r := by
  simp only [rows, Law.prodE, flag, survival, Law.const, Data.alive, tagged]
  rw [Law.swap P]
  apply Law.congr
  intro i
  let dest := fun ω => (R (A ω).view).complete i
  let coeff := fun j ω => if dest ω = j then w (A ω).F i else 0
  have htest (j : ι) := (hRate j).test (coeff j) (by
    intro x y he
    have he' : (A x).view = (A y).view := he
    have hf : (A x).F = (A y).F := congrArg Prod.fst he'
    unfold coeff dest
    rw [he', hf])
  have heq := sum_congr (s₁ := (univ : Finset ι)) rfl (fun j _ => htest j)
  rw [← P.sumE, ← P.sumE] at heq
  simpa only [coeff, dest, mul_ite, mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_comm]
    using heq.symm

variable {P Q A B R} {γ K error : ℝ} {m n : ι × Ω × Θ → ℝ}

theorem W_cross (hg : 0 < γ) (hB : Noise Q B γ)
    (h : ∀ ω, (A ω).Valid R K) (hn : RichMean P Q A B n)
    (h26 : P.E (fun ω => (A ω).finalPenalty R) ≤ error) :
    γ * (density P A - 2 * error) ≤ (rows P Q ι).E (fun z => n z * W A B R z) := by
  have htest (i : ι) := (hn i).test
    (fun w => (A w.1).chosen R i (B w.2))
    (fun w w' he => Data.chosen_known (h w.1) (h w'.1) he)
  calc
    _ ≤ P.E (fun ω => (Law.uniform ι).E (fun i =>
        γ * ((A ω).alive R i - 2 * (A ω).bad R i))) := by
      simp only [Law.scale _ γ, Law.sub, Law.scale _ 2, Data.alive_avg, Data.bad_avg]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left h26
        (by norm_num : (0:ℝ) ≤ 2)) _) hg.le
    _ ≤ P.E (fun ω => (Law.uniform ι).E (fun i =>
        Q.E (fun t => (A ω).X i * (A ω).chosen R i (B t)))) :=
      P.mono fun ω => (Law.uniform ι).mono (Data.chosen_cross (h ω) hB hg)
    _ = _ := by
      rw [Law.swap P, rows, Law.prodE]
      apply Law.congr
      intro i
      exact (P.prodE Q (fun b => (A b.1).X i * (A b.1).chosen R i (B b.2))).symm.trans
        (htest i).symm

theorem flag_jensen (hm : OldMean P Q A B m) (hn : RichMean P Q A B n)
    (w : D → ι → ℝ) (hw : ∀ d i, 0 ≤ w d i) :
    (rows P Q ι).E (fun z => flag A w z * (m z)^2) ≤
    (rows P Q ι).E (fun z => flag A w z * (n z)^2) := by
  simp only [rows, Law.prodE (Law.uniform ι), flag]
  apply Law.mono
  intro i
  refine (hm i).weighted (hn i) (fun a b h => congrArg Prod.fst h)
    (fun z => w (A z.1).F i) (fun _ => hw _ _) ?_
  intro a b h
  have hf : (A a.1).F = (A b.1).F := congrArg Prod.fst h
  rw [hf]

/-- Q10, equation (27). The flag is a function of the old side information.
The completed permutation is allowed to use both sets of public flags. -/
theorem eq27 {e : ℝ} (hg : 0 < γ) (hB : Noise Q B γ)
    (h : ∀ ω, (A ω).Valid R K) (hm : OldMean P Q A B m) (hn : RichMean P Q A B n)
    (h23 : risk P Q n ≤ γ^2 * (density P A + e))
    (h26 : P.E (fun ω => (A ω).finalPenalty R) ≤ error)
    (w r : D → ι → ℝ) (hw : ∀ d i, 0 ≤ w d i ∧ w d i ≤ 1)
    (hRate : MaskRates P A r) :
    (rows P Q ι).E (fun z => flag A w z * (m z)^2) ≤
      γ^2 * tagged P A R w r + γ^2 * e₄ e error := by
  have hs (z : ι × Ω × Θ) : (W A B R z)^2 ≤ survival A R z :=
    Data.chosen_sq (h z.2.1) z.1 _ (hB.sign _)
  have hW := ((rows P Q ι).mono hs).trans_eq (survival_avg P Q A R)
  have hdiff := Law.approximate_signal hg (density_bounds P A).2 h23
    (W_cross hg hB h hn h26) hW
  rw [← tagged_avg P Q A R w r hRate]
  refine (flag_jensen hm hn w (fun d i => (hw d i).1)).trans ?_
  exact Law.weighted_upper (w := flag A w) (fun _ => hw _ _) hs hdiff

/-- Combine the unweighted and weighted estimates on one and the same
sample. This is the normalized version of (28), with B* = β γ². -/
theorem eq28 {δ ρ δ₀ β L : ℝ}
    (hg : 0 < γ) (hsmall : γ^2 ≤ 1/4)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ) (hr' : 2*ρ < 1) (hb : 0 ≤ β)
    (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hB : Noise Q B γ)
    (h : ∀ ω, (A ω).Valid R K) (h21 : P.E (fun ω => (A ω).penalty R) ≤ δ₀)
    (hm : OldMean P Q A B m) (hn : RichMean P Q A B n)
    (h10 : (rows P Q ι).E (fun z => loss (m z)) ≤
      2 * Real.log 2 * δ + loss γ * density P A)
    (h23 : (1 - 2*ρ) * risk P Q n ≤
      2 * Real.log 2 * δ + loss γ * (density P A + 2*ρ))
    (h26 : P.E (fun ω => (A ω).finalPenalty R) ≤ error)
    (w r : D → ι → ℝ) (hw : ∀ d i, 0 ≤ w d i ∧ w d i ≤ 1)
    (hRate : MaskRates P A r)
    (h9 : L ≤ (rows P Q ι).E (fun z => (1 + β * flag A w z) * (m z)^2)) :
    L ≤ γ^2 * density P A + β * γ^2 * tagged P A R w r +
      (R₄ γ δ δ₀ K (e₁ γ δ ρ) + β * γ^2 * e₄ (e₁ γ δ ρ) error) := by
  have h22 := eq22 hg hsmall hd hr hr' hd₀ hK hB h h21 hm hn h10 h23
  have h27 := eq27 hg hB h hm hn
    (enrich_bound hg hsmall hd hr hr' (density_bounds P A).1 (density_bounds P A).2 h23)
    h26 w r hw hRate
  have hle : share P A R ≤ density P A :=
    P.mono fun ω => Data.coverage_le_rate (A ω) R
  have hdisc := mul_nonneg (show 0 ≤ γ^4 / 6 by positivity) (sub_nonneg.mpr hle)
  have hsum : L ≤ risk P Q m + β * (rows P Q ι).E (fun z => flag A w z * (m z)^2) := by
    simpa only [add_mul, one_mul, mul_assoc, Law.add, Law.scale _ β, risk] using h9
  linarith only [hsum, h22, hdisc, mul_le_mul_of_nonneg_left h27 hb]

end Weighted

#print axioms eq27
#print axioms eq28

end QGapFourth

