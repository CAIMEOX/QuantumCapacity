import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Q11. Adaptive signed matchings and one-coordinate resampling

Finite spaces only. All expectations are sums against one arbitrary joint law.
The two sides do not use different copies of the data. A public observation may
contain any extra samples and must support the stated single-flag updates.

The proof pairs a linear order with its reverse. Each changed arrow is charged
exactly once. The new endpoints need not be distinct. Logarithms in intermediate
code lengths are natural. Entropies and final error parameters are in bits.
-/
noncomputable section
namespace QGap.Resampling

open Finset Real

variable {Ω Z I : Type} [Fintype Ω]

/-- A finite law. In particular, there is no full-support condition. -/
structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ w, 0 ≤ mass w
  total : ∑ w, mass w = 1

def E (P : Law Ω) (f : Ω → ℝ) : ℝ := ∑ w, P.mass w * f w

lemma E_congr (P : Law Ω) {f g : Ω → ℝ} (h : ∀ w, f w = g w) : E P f = E P g :=
  congrArg (E P) (funext h)

lemma E_mono (P : Law Ω) {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : E P f ≤ E P g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (P.nonneg w)

lemma E_const (P : Law Ω) (c : ℝ) : E P (fun _ => c) = c := by
  rw [E, ← sum_mul, P.total, one_mul]

lemma E_sub (P : Law Ω) (f g : Ω → ℝ) :
    E P (fun w => f w - g w) = E P f - E P g := by
  simp only [E, mul_sub, sum_sub_distrib]

lemma E_add (P : Law Ω) (f g : Ω → ℝ) :
    E P (fun w => f w + g w) = E P f + E P g := by
  simp only [E, mul_add, sum_add_distrib]

lemma E_mul (P : Law Ω) (a : ℝ) (f : Ω → ℝ) :
    E P (fun w => a * f w) = a * E P f := by
  simp only [E, mul_sum, mul_left_comm a]

lemma E_sum [Fintype I] (P : Law Ω) (f : I → Ω → ℝ) :
    E P (fun w => ∑ i, f i w) = ∑ i, E P (f i) := by
  simp only [E, mul_sum]
  exact sum_comm

lemma abs_E (P : Law Ω) (f : Ω → ℝ) : |E P f| ≤ E P (fun w => |f w|) := by
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun w _ => by rw [abs_mul, abs_of_nonneg (P.nonneg w)]

def bitH (p : ℝ) : ℝ := -(p * log p + (1 - p) * log (1 - p)) / log 2

lemma ln2 : 0 < log 2 := log_pos (by norm_num)

lemma bitH_id (p : ℝ) :
    log 2 * bitH p = -(p * log p + (1 - p) * log (1 - p)) := by
  rw [bitH, mul_div_cancel₀ _ ln2.ne']

section Entropy

variable {A : Type} [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]

def joint (P : Law Ω) (z : Ω → Z) (y : Ω → A) (v : Z) (a : A) : ℝ :=
  E P fun w => if z w = v then (if y w = a then 1 else 0) else 0

def marginal (P : Law Ω) (z : Ω → Z) (y : Ω → A) (v : Z) : ℝ :=
  ∑ a, joint P z y v a

def condH (P : Law Ω) (z : Ω → Z) (y : Ω → A) : ℝ :=
  -(∑ v, ∑ a, joint P z y v a * log (joint P z y v a / marginal P z y v)) / log 2

omit [Fintype A] [Fintype Z] in
lemma joint_nonneg (P : Law Ω) (z : Ω → Z) (y : Ω → A) (v : Z) (a : A) :
    0 ≤ joint P z y v a := by
  unfold joint
  apply le_trans (E_const P 0).ge
  apply E_mono
  intro w
  split_ifs <;> norm_num

lemma E_joint (P : Law Ω) (z : Ω → Z) (y : Ω → A) (f : Z → A → ℝ) :
    E P (fun w => f (z w) (y w)) = ∑ v, ∑ a, joint P z y v a * f v a := by
  have shift (v : Z) (a : A) :
      joint P z y v a * f v a =
        E P (fun w => if z w = v then (if y w = a then f v a else 0) else 0) := by
    rw [joint, mul_comm, ← E_mul]
    apply E_congr
    intro w
    split_ifs <;> ring
  have step (v : Z) := E_sum P (fun a w => if z w = v then (if y w = a then f v a else 0) else 0)
  simp_rw [shift, ← step]
  rw [← E_sum P (fun v w => ∑ a, if z w = v then (if y w = a then f v a else 0) else 0)]
  · apply E_congr
    intro w
    rw [sum_eq_single (z w)]
    · simp
    · intro v _ hne
      simp [Ne.symm hne]
    · simp


lemma log_score_one {j m q : ℝ} (hj : 0 ≤ j) (hm : j ≤ m) (hq : 0 < q) :
    j * log q ≤ j * log (j / m) + (m * q - j) := by
  rcases hj.eq_or_lt with h | h
  · subst j
    simp
    exact mul_nonneg hm hq.le
  have hm' : 0 < m := h.trans_le hm
  have hmg := div_pos h hm'
  have key := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hq hmg)) h.le
  rw [log_div hq.ne' hmg.ne', mul_sub, mul_sub, mul_one] at key
  have algebra : j * (q / (j / m)) = m * q := by field_simp
  rw [algebra] at key
  linarith only [key]

/-- The only entropy inequality needed for the coding argument is Gibbs'
inequality on finite conditional distributions. Empty fibers are harmless. -/
lemma log_score (P : Law Ω) (z : Ω → Z) (y : Ω → A) (q : Z → A → ℝ)
    (hq : ∀ v a, 0 < q v a) (ht : ∀ v, ∑ a, q v a = 1) :
    E P (fun w => log (q (z w) (y w))) ≤ -(log 2 * condH P z y) := by
  rw [condH, mul_div_cancel₀ _ ln2.ne', neg_neg, E_joint P z y (fun v a => log (q v a))]
  apply sum_le_sum
  intro v _
  have bound := sum_le_sum (s := univ) fun (a : A) _ =>
    log_score_one (joint_nonneg P z y v a)
      (single_le_sum (fun a _ => joint_nonneg P z y v a) (mem_univ a)) (hq v a)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ht v, mul_one, sub_self, add_zero] at bound
  exact bound

end Entropy


/-- Upper bound on the expected log-likelihood of *any* observation-dependent
positive normalized code. The entropy hypothesis gives this by log_score. -/
def CodeBound [Fintype I] [DecidableEq I] (P : Law Ω) (z : Ω → Z)
    (y : Ω → I → Bool) (D : ℝ) : Prop :=
  ∀ q : Z → (I → Bool) → ℝ, (∀ v x, 0 < q v x) → (∀ v, ∑ x, q v x = 1) →
    E P (fun w => log (q (z w) (y w))) ≤ log 2 * (D - Fintype.card I)

lemma codeBound_of_entropy [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
    (P : Law Ω) (z : Ω → Z) (y : Ω → I → Bool) {D : ℝ}
    (h : (Fintype.card I : ℝ) - D ≤ condH P z y) : CodeBound P z y D := by
  intro q hq ht
  exact (log_score P z y q hq ht).trans (by
    linarith only [mul_le_mul_of_nonneg_left h ln2.le])

def miss (a b : Bool) : ℝ := if a = b then 0 else 1

lemma miss_nonneg (a b : Bool) : 0 ≤ miss a b := by unfold miss; split <;> norm_num

/-- A signed matching. Signs are encoded by XOR. -/
structure Match (I : Type) where
  perm : Equiv.Perm I
  sign : I → Bool

def Match.inv (m : Match I) : Match I :=
  ⟨m.perm.symm, fun i => m.sign (m.perm.symm i)⟩

def mistakes [Fintype I] (m : Match I) (x y : I → Bool) : ℝ :=
  ∑ i, miss (x i) (y (m.perm i) ^^ m.sign i)

lemma mistakes_inv [Fintype I] (m : Match I) (x y : I → Bool) :
    mistakes m.inv y x = mistakes m x y := by
  unfold mistakes
  rw [← Equiv.sum_comp m.perm]
  apply Fintype.sum_congr
  intro i
  simp only [Match.inv, Equiv.symm_apply_apply]
  cases x i <;> cases y (m.perm i) <;> cases m.sign i <;> rfl

/-- Only the original assignment has to be a permutation. Counterfactual
endpoints can coincide arbitrarily. -/
structure Arrows (I : Type) where
  old : Match I
  dest : I → I
  label : I → Bool

def Arrows.changed [DecidableEq I] (a : Arrows I) (i : I) : ℝ :=
  if a.dest i = a.old.perm i then 0 else 1

def Arrows.err (a : Arrows I) (x y : I → Bool) (i : I) : ℝ :=
  miss (x i) (y (a.dest i) ^^ a.label i)

/-- Replace an old endpoint bit by its prediction error only if the new
endpoint occurs earlier in this order. -/
def residual (r : I → I → Prop) [DecidableRel r] (a : Arrows I)
    (y : I → Bool) (i : I) : Bool :=
  if r (a.dest i) (a.old.perm i)
  then (y (a.old.perm i) ^^ a.old.sign i) ^^ (y (a.dest i) ^^ a.label i)
  else y (a.old.perm i)

lemma residual_injective (r : I → I → Prop) [DecidableRel r] (hr : WellFounded r)
    (a : Arrows I) : Function.Injective (residual r a) := by
  intro x y h
  funext j
  induction j using hr.induction with
  | h j ih =>
    obtain ⟨i, rfl⟩ := a.old.perm.surjective j
    have he := congrFun h i
    by_cases hji : r (a.dest i) (a.old.perm i)
    · simp only [residual, ite_eq_left hji, ih _ hji, Bool.xor_left_inj] at he
      exact he
    · simpa only [residual, ite_eq_right hji] using he

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma coin_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (b : Bool) : 0 < coin p b := by
  unfold coin
  split <;> linarith

lemma coin_sum (p : ℝ) : ∑ b, coin p b = 1 := by
  simp only [Fintype.sum_bool, coin, ↓reduceIte, Bool.false_eq_true]
  ring

variable [Fintype I]

lemma product_normalized [DecidableEq I] (p : I → ℝ)
    (e : (I → Bool) → (I → Bool)) (he : Function.Injective e) :
    ∑ x, ∏ i, coin (p i) (e x i) = 1 := by
  let f := Equiv.ofBijective e ⟨he, Finite.injective_iff_surjective.mp he⟩
  calc
    _ = ∑ x : I → Bool, ∏ i, coin (p i) (x i) :=
      f.sum_comp (fun x => ∏ i, coin (p i) (x i))
    _ = ∏ i, ∑ b, coin (p i) b :=
      (Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => coin (p i) b)).symm
    _ = 1 := by simp only [coin_sum, prod_const_one]

def code (p : ℝ) (r : I → I → Prop) [DecidableRel r] (a : Arrows I) (y : I → Bool) : ℝ :=
  ∏ i, coin (if r (a.dest i) (a.old.perm i) then p else 1/2) (residual r a y i)

lemma code_normalized [DecidableEq I] (p : ℝ) (r : I → I → Prop) [DecidableRel r]
    (hr : WellFounded r) (a : Arrows I) : ∑ y, code p r a y = 1 :=
  product_normalized _ _ (residual_injective r hr a)

lemma coin_cond_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (c : Prop) [Decidable c] (b : Bool) : 0 < coin (if c then p else 1/2) b := by
  apply coin_pos <;> split <;> first | assumption | norm_num

lemma code_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (r : I → I → Prop) [DecidableRel r] (a : Arrows I) (y : I → Bool) :
    0 < code p r a y := prod_pos fun _ _ => coin_cond_pos hp hp' _ _

lemma code_log {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (r : I → I → Prop) [DecidableRel r] (a : Arrows I) (y : I → Bool) :
    log (code p r a y) =
      ∑ i, log (coin (if r (a.dest i) (a.old.perm i) then p else 1/2) (residual r a y i)) :=
  log_prod fun _ _ => (coin_cond_pos hp hp' _ _).ne'


def penalty (p : ℝ) : ℝ := log (1 - p) - log p

lemma penalty_nonneg {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) : 0 ≤ penalty p :=
  sub_nonneg.mpr (log_le_log hp (by linarith))

lemma coin_log_lower {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (x a b : Bool) :
    log (1 - p) - penalty p * (miss x a + miss x b) ≤ log (coin p (a ^^ b)) := by
  have h := penalty_nonneg hp hp'
  unfold penalty at *
  cases x <;> cases a <;> cases b <;> norm_num [coin, miss] <;> linarith

lemma coin_half (b : Bool) : log (coin (1 / 2) b) = -log 2 := by
  have he : coin (1 / 2) b = 2⁻¹ := by cases b <;> norm_num [coin]
  rw [he, log_inv]

variable [LinearOrder I]

omit [Fintype I] in
/-- At a changed row precisely one of the two codes can predict the old bit.
The only loss besides its log-probability is paid by the two matching errors. -/
lemma pair_row {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (a : Arrows I) (x y : I → Bool) (i : I) :
    log 2 * a.changed i ≤
      log (coin (if a.dest i < a.old.perm i then p else 1/2) (residual (· < ·) a y i)) +
      log (coin (if a.dest i > a.old.perm i then p else 1/2) (residual (· > ·) a y i)) +
      (2 * log 2 - log (1 - p)) + penalty p *
        (miss (x i) (y (a.old.perm i) ^^ a.old.sign i) + a.err x y i) := by
  have h := coin_log_lower hp hp' (x i) (y (a.old.perm i) ^^ a.old.sign i)
    (y (a.dest i) ^^ a.label i)
  rcases lt_trichotomy (a.dest i) (a.old.perm i) with hlt | he | hgt
  · simp only [Arrows.changed, Arrows.err, residual, gt_iff_lt, hlt, hlt.ne, hlt.not_gt,
      ↓reduceIte, coin_half]
    linarith only [h]
  · have h₁ := mul_nonneg (penalty_nonneg hp hp')
      (add_nonneg (miss_nonneg (x i) (y (a.old.perm i) ^^ a.old.sign i))
        (show 0 ≤ a.err x y i from miss_nonneg ..))
    have h₂ := log_nonpos (show 0 ≤ 1 - p by linarith) (by linarith)
    simp only [Arrows.changed, he, lt_self_iff_false, gt_iff_lt, ↓reduceIte, coin_half]
    linarith only [h₁, h₂]
  · simp only [Arrows.changed, Arrows.err, residual, gt_iff_lt, hgt, hgt.ne', hgt.not_gt,
      ↓reduceIte, coin_half]
    linarith only [h]

lemma pair_cost {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (a : Arrows I) (x y : I → Bool) :
    log 2 * (∑ i, a.changed i) ≤
      log (code p (· < ·) a y) + log (code p (· > ·) a y) +
      (2 * log 2 - log (1 - p)) * Fintype.card I +
      penalty p * (mistakes a.old x y + ∑ i, a.err x y i) := by
  have hp1 : p < 1 := by linarith
  have h := sum_le_sum (s := univ) (fun i _ => pair_row hp hp' a x y i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  rw [code_log hp hp1, code_log hp hp1, mul_comm _ (Fintype.card I : ℝ), mistakes]
  exact h

/-- Entropy accounting for any arrow field determined by the observation.
The fields are allowed to depend on a fixed extra independent public bit. -/
lemma arrow_cost {P : Law Ω} {z : Ω → Z} {y : Ω → I → Bool}
    {D p : ℝ} (hy : CodeBound P z y D) (x : Ω → I → Bool)
    (hp : 0 < p) (hp' : p ≤ 1/2) (a : Z → Arrows I) :
    log 2 * E P (fun w => ∑ i, (a (z w)).changed i) ≤
      2 * log 2 * D - log (1 - p) * Fintype.card I + penalty p *
      (E P (fun w => mistakes (a (z w)).old (x w) (y w)) +
       E P (fun w => ∑ i, (a (z w)).err (x w) (y w) i)) := by
  have hp1 : p < 1 := by linarith
  have bound (r : I → I → Prop) [DecidableRel r] (hr : WellFounded r) :=
    hy (fun v => code p r (a v)) (fun _ _ => code_pos hp hp1 ..)
      (fun _ => code_normalized p r hr _)
  have lo := bound (· < ·) wellFounded_lt
  have hi := bound (· > ·) wellFounded_gt
  have h := E_mono P (fun w => pair_cost hp hp' (a (z w)) (x w) (y w))
  rw [E_mul, E_add, E_add, E_add, E_const, E_mul, E_add] at h
  linarith only [h, lo, hi]


/-! ### Single-coordinate refresh

Fix a row i. Conditional on all raw data, side-sample seeds and other flags,
the original flag is Bernoulli with parameter theta. Integrating this statement
against any test function is the stationarity identity in Refresh. No uniformity
or independence is imposed on the joint data themselves.
-/

def mix (a : ℝ) (f : Bool → ℝ) : ℝ := a * f true + (1 - a) * f false

structure Refresh (P : Law Ω) (z : Ω → Z) (I : Type) where
  bit : Ω → I → Bool
  theta : Ω → I → ℝ
  set : Ω → I → Bool → Ω
  showSet : Z → I → Bool → Z
  low : ∀ w i, 1/4 ≤ theta w i
  high : ∀ w i, theta w i ≤ 3/4
  set_bit : ∀ w i b, bit (set w i b) i = b
  set_theta : ∀ w i b, theta (set w i b) i = theta w i
  observable : ∀ w i b, z (set w i b) = showSet (z w) i b
  stationary : ∀ i (f : Ω → ℝ), E P f =
    E P (fun w => mix (theta w i) (fun b => f (set w i b)))

variable {P : Law Ω} {z : Ω → Z} (R : Refresh P z I)

def Stable {A : Type} (f : Ω → A) : Prop := ∀ w i b, f (R.set w i b) = f w

def cf (R : Refresh P z I) (m : Z → Match I) (b : Bool) (v : Z) : Arrows I where
  old := m v
  dest i := (m (R.showSet v i b)).perm i
  label i := (m (R.showSet v i b)).sign i

def changes (m : Z → Match I) (b : Bool) : ℝ :=
  E P fun w => ∑ i, (cf R m b (z w)).changed i

def newErrors (m : Z → Match I) (x y : Ω → I → Bool) (b : Bool) : ℝ :=
  E P fun w => ∑ i, (cf R m b (z w)).err (x w) (y w) i

def oldErrors (P : Law Ω) (z : Ω → Z) (m : Z → Match I) (x y : Ω → I → Bool) : ℝ :=
  E P fun w => mistakes (m (z w)) (x w) (y w)

omit [Fintype I] [LinearOrder I] in
lemma fair_one (i : I) (f : Ω → ℝ) (hf : ∀ w, 0 ≤ f w) :
    E P (fun w => f (R.set w i true)) + E P (fun w => f (R.set w i false))
      ≤ 4 * E P f := by
  rw [R.stationary i f, ← E_add, ← E_mul]
  apply E_mono
  intro w
  unfold mix
  linarith only [mul_le_mul_of_nonneg_right (R.low w i) (hf (R.set w i true)),
    mul_le_mul_of_nonneg_right (R.high w i) (hf (R.set w i false))]

omit [LinearOrder I] in
/-- Twice the sum of error probabilities under a fresh independent fair bit
is bounded by four times the original sum. Each i pays for only its own row. -/
lemma fair_errors (m : Z → Match I) (x y : Ω → I → Bool)
    (hx : Stable R x) (hy : Stable R y) :
    newErrors R m x y true + newErrors R m x y false ≤ 4 * oldErrors P z m x y := by
  let f (i : I) (w : Ω) := miss (x w i) (y w ((m (z w)).perm i) ^^ (m (z w)).sign i)
  have he (b : Bool) : newErrors R m x y b = ∑ i, E P (fun w => f i (R.set w i b)) := by
    rw [newErrors, ← E_sum P (fun i w => f i (R.set w i b))]
    apply E_congr
    intro w
    apply Fintype.sum_congr
    intro i
    simp only [f, hx w i b, hy w i b, R.observable, Arrows.err, cf]
  have h₀ : oldErrors P z m x y = ∑ i, E P (f i) := E_sum P f
  rw [he, he, h₀, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => fair_one R i (f i) (fun _ => miss_nonneg ..)

/-- The fair bit is integrated by adding the two fixed replacement choices
and dividing by two. No conditioning on hidden side information is used. -/
lemma fair_changes (m : Z → Match I) (x y : Ω → I → Bool)
    (hx : Stable R x) (hy : Stable R y) {D η : ℝ}
    (hs : CodeBound P z y D) (he : oldErrors P z m x y ≤ η * Fintype.card I)
    (hη : 0 < η) (hη' : 3 * η ≤ 1/2) :
    changes R m true + changes R m false ≤
      2 * (2 * D + bitH (3 * η) * Fintype.card I) := by
  have hp : 0 < 3 * η := by positivity
  have cost (b : Bool) :
      log 2 * changes R m b ≤
        2 * log 2 * D - log (1 - 3 * η) * Fintype.card I +
          penalty (3 * η) * (oldErrors P z m x y + newErrors R m x y b) :=
    arrow_cost hs x hp hη' (cf R m b)
  have hm : oldErrors P z m x y + newErrors R m x y true +
      (oldErrors P z m x y + newErrors R m x y false) ≤ 6 * η * Fintype.card I := by
    linarith only [he, fair_errors R m x y hx hy]
  have hu := mul_le_mul_of_nonneg_left hm (penalty_nonneg hp hη')
  unfold penalty at cost hu
  apply le_of_mul_le_mul_left _ ln2
  have hh := congrArg (fun a : ℝ => a * Fintype.card I) (bitH_id (3 * η))
  linarith only [cost true, cost false, hu, hh]


/-! ### Weighted bias

A direct covariance identity integrates the *true* refresh exactly, so it is
unnecessary to pay the paper's second density factor of two. For an arbitrary
unit-interval observable of the flag, initial and replacement choices differ
by a scalar covariance bounded by 1/4 times the oscillation of the selected
payoff. This also works for the two values r0 and r1 in the reverse direction.
-/

def UnitRange {A : Type} (g : A → ℝ) : Prop := ∀ u, 0 ≤ g u ∧ g u ≤ 1

lemma abs_unit_diff {A : Type} {g : A → ℝ} (h : UnitRange g) (a b : A) :
    |g a - g b| ≤ 1 := by
  rcases h a with ⟨ha, ha'⟩
  rcases h b with ⟨hb, hb'⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma mix_unit {a : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 3/4) {g : Bool → ℝ}
    (hg : UnitRange g) : 0 ≤ mix a g ∧ mix a g ≤ 1 := by
  have h₀ : 0 ≤ a := by linarith
  have h₁ : 0 ≤ 1 - a := by linarith
  refine ⟨add_nonneg (mul_nonneg h₀ (hg true).1) (mul_nonneg h₁ (hg false).1), ?_⟩
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (hg true).2 h₀,
    mul_le_mul_of_nonneg_left (hg false).2 h₁]

lemma conditional_covariance (a : ℝ) (g f : Bool → ℝ) :
    mix a (fun b => g b * f b - mix a g * f b) =
      a * (1 - a) * (g true - g false) * (f true - f false) := by
  unfold mix
  ring

lemma covariance_bound {a : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 3/4)
    {g : Bool → ℝ} (hg : UnitRange g) (f : Bool → ℝ) :
    |mix a (fun b => g b * f b - mix a g * f b)| ≤ 1/4 * |f true - f false| := by
  have h : 0 ≤ a * (1 - a) := mul_nonneg (by linarith) (by linarith)
  have hmax : a * (1 - a) ≤ 1/4 := by nlinarith only [sq_nonneg (a - 1/2)]
  rw [conditional_covariance, abs_mul, abs_mul, abs_of_nonneg h]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_left (abs_unit_diff hg true false) h).trans
  rwa [mul_one]

omit [Fintype I] [LinearOrder I] in
lemma oscillation [DecidableEq I] (o t f : I) (W : I → ℝ) (hW : UnitRange W) :
    |W t - W f| ≤ (if t = o then (0 : ℝ) else 1) + (if f = o then 0 else 1) := by
  have h := abs_unit_diff hW t f
  by_cases ht : t = o
  · by_cases hf : f = o
    · simp [ht, hf]
    · rw [ite_eq_left ht, ite_eq_right hf, zero_add]
      exact h
  · split_ifs <;> linarith

omit [Fintype I] in
/-- The payoff can depend on all data and the opposite family of flags.
It is unchanged under an update of the flag currently being averaged out. -/
lemma row_bias (m : Z → Match I) (g : Bool → ℝ) (hg : UnitRange g)
    (W : Ω → I → ℝ) (hW : ∀ w, UnitRange (W w)) (hs : Stable R W) (i : I) :
    |E P (fun w => g (R.bit w i) * W w ((m (z w)).perm i) -
              mix (R.theta w i) g * W w ((m (z w)).perm i))| ≤
      1/4 * E P (fun w => (cf R m true (z w)).changed i +
        (cf R m false (z w)).changed i) := by
  rw [R.stationary i, ← E_mul]
  apply (abs_E P _).trans
  apply E_mono
  intro w
  simp only [R.set_bit, R.set_theta, hs w i, R.observable]
  let d (b : Bool) := (m (R.showSet (z w) i b)).perm i
  apply (covariance_bound (R.low w i) (R.high w i) hg (fun b => W w (d b))).trans
  exact mul_le_mul_of_nonneg_left (oscillation ((m (z w)).perm i) (d true) (d false)
    (W w) (hW w)) (by norm_num)

def score (P : Law Ω) (z : Ω → Z) (m : Z → Match I) (U V : Ω → I → ℝ) :=
  E P (fun w => ∑ i, U w i * V w ((m (z w)).perm i))

def raw (g : Bool → ℝ) (w : Ω) (i : I) := g (R.bit w i)

def avg (g : Bool → ℝ) (w : Ω) (i : I) := mix (R.theta w i) g

lemma total_bias (m : Z → Match I) (g : Bool → ℝ) (hg : UnitRange g)
    (W : Ω → I → ℝ) (hW : ∀ w, UnitRange (W w)) (hs : Stable R W) :
    |score P z m (raw R g) W - score P z m (avg R g) W| ≤
      1/4 * (changes R m true + changes R m false) := by
  unfold score changes raw avg
  rw [← E_sub, ← E_add]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  let f (i : I) (w : Ω) := g (R.bit w i) * W w ((m (z w)).perm i) -
    mix (R.theta w i) g * W w ((m (z w)).perm i)
  let d (i : I) (w : Ω) := (cf R m true (z w)).changed i + (cf R m false (z w)).changed i
  rw [E_sum P f, E_sum P d, mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun i _ => row_bias R m g hg W hW hs i

/-- One direction of the adaptive de-biasing argument. -/
lemma debias_one (m : Z → Match I) (x y : Ω → I → Bool)
    (hx : Stable R x) (hy : Stable R y) {D η : ℝ}
    (hs : CodeBound P z y D) (he : oldErrors P z m x y ≤ η * Fintype.card I)
    (hη : 0 < η) (hη' : 3 * η ≤ 1/2) (g : Bool → ℝ) (hg : UnitRange g)
    (W : Ω → I → ℝ) (hW : ∀ w, UnitRange (W w)) (hsW : Stable R W) :
    |score P z m (raw R g) W - score P z m (avg R g) W| ≤
      (2 * D + bitH (3 * η) * Fintype.card I) / 2 := by
  apply (total_bias R m g hg W hW hsW).trans
  linarith only [fair_changes R m x y hx hy hs he hη hη']


/-! ### Passing the code bound through an approximate signed match

Instead of using a separate Fano inequality, mix any code on y with an
independent product error code for x given y. The resulting code on x is
normalized. Its log-likelihood dominates the log-likelihood of the actual y
plus the log-likelihood of its actual error string.
-/

def noise (p : ℝ) (m : Match I) (x y : I → Bool) : ℝ :=
  ∏ i, coin p (x i ^^ (y (m.perm i) ^^ m.sign i))

omit [LinearOrder I] in
lemma noise_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (m : Match I) (x y : I → Bool) :
    0 < noise p m x y := prod_pos fun _ _ => coin_pos hp hp' _

omit [LinearOrder I] in
lemma noise_total [DecidableEq I] (p : ℝ) (m : Match I) (y : I → Bool) :
    ∑ x, noise p m x y = 1 := by
  apply product_normalized (fun _ => p) (fun x i => x i ^^ (y (m.perm i) ^^ m.sign i))
  intro u v h
  funext i
  exact Bool.xor_left_inj.mp (congrFun h i)

lemma coin_xor (p : ℝ) (a b : Bool) :
    log (coin p (a ^^ b)) = log (1 - p) - penalty p * miss a b := by
  cases a <;> cases b <;> norm_num [coin, penalty, miss]

omit [LinearOrder I] in
lemma noise_log {p : ℝ} (hp : 0 < p) (hp' : p < 1) (m : Match I) (x y : I → Bool) :
    log (noise p m x y) = log (1 - p) * Fintype.card I - penalty p * mistakes m x y := by
  unfold noise mistakes
  rw [log_prod (fun _ _ => (coin_pos hp hp' _).ne')]
  simp only [coin_xor, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm (Fintype.card I : ℝ)]

omit [LinearOrder I] in
lemma codeBound_transfer [DecidableEq I] (m : Z → Match I) (x y : Ω → I → Bool)
    {D η : ℝ} (hs : CodeBound P z x D)
    (he : oldErrors P z m x y ≤ η * Fintype.card I) (hη : 0 < η) (hη' : η ≤ 1/2) :
    CodeBound P z y (D + bitH η * Fintype.card I) := by
  intro q hq ht
  have hη1 : η < 1 := by linarith
  let r (v : Z) (s : I → Bool) := ∑ t, q v t * noise η (m v) s t
  have single (v : Z) (s t : I → Bool) : q v t * noise η (m v) s t ≤ r v s :=
    single_le_sum (fun a _ => (mul_pos (hq v a) (noise_pos hη hη1 (m v) s a)).le) (mem_univ t)
  have hr (v : Z) (s : I → Bool) : 0 < r v s :=
    (mul_pos (hq v s) (noise_pos hη hη1 ..)).trans_le (single v s s)
  have hr₁ (v : Z) : ∑ s, r v s = 1 := by
    unfold r
    rw [sum_comm]
    simp only [← mul_sum, noise_total, mul_one, ht]
  have lower (w : Ω) : log (q (z w) (y w)) +
      (log (1 - η) * Fintype.card I - penalty η * mistakes (m (z w)) (x w) (y w)) ≤
        log (r (z w) (x w)) := by
    have ht' := log_le_log (mul_pos (hq (z w) (y w)) (noise_pos hη hη1 ..))
      (single (z w) (x w) (y w))
    rw [log_mul (hq _ _).ne' (noise_pos hη hη1 ..).ne', noise_log hη hη1] at ht'
    exact ht'
  have key := (E_mono P lower).trans (hs r hr hr₁)
  rw [E_add, E_sub, E_const, E_mul] at key
  have fee := mul_le_mul_of_nonneg_left he (penalty_nonneg hη hη')
  unfold oldErrors penalty at fee
  unfold penalty at key
  have idh := congrArg (fun a : ℝ => a * Fintype.card I) (bitH_id η)
  linarith only [key, fee, idh]

omit [LinearOrder I] in
lemma score_inv (P : Law Ω) (z : Ω → Z) (m : Z → Match I) (U V : Ω → I → ℝ) :
    score P z (fun v => (m v).inv) V U = score P z m U V := by
  apply E_congr
  intro w
  rw [← Equiv.sum_comp (m (z w)).perm]
  apply Fintype.sum_congr
  intro i
  simp only [Match.inv, Equiv.symm_apply_apply, mul_comm]

omit [LinearOrder I] in
lemma oldErrors_inv (P : Law Ω) (z : Ω → Z) (m : Z → Match I) (x y : Ω → I → Bool) :
    oldErrors P z (fun v => (m v).inv) y x = oldErrors P z m x y :=
  E_congr P fun w => mistakes_inv (m (z w)) (x w) (y w)

/-- Both flag families may affect a single permutation-valued rule. The upper
bound in this theorem is smaller than the paper's e5. -/
theorem debias_both (A B : Refresh P z I) (m : Z → Match I) (x y : Ω → I → Bool)
    (hAx : Stable A x) (hAy : Stable A y) (hBx : Stable B x) (hBy : Stable B y)
    (hAB : Stable A B.bit) (hBA : Stable B A.theta) {η : ℝ}
    (hs : CodeBound P z x (η * Fintype.card I))
    (he : oldErrors P z m x y ≤ η * Fintype.card I)
    (hη : 0 < η) (hη' : 3 * η ≤ 1/2)
    (g h : Bool → ℝ) (hg : UnitRange g) (hh : UnitRange h) :
    |score P z m (raw A g) (raw B h) - score P z m (avg A g) (avg B h)| ≤
      (2 * η + bitH η + bitH (3 * η)) * Fintype.card I := by
  have hy := codeBound_transfer m x y hs he hη (by linarith)
  have wA (w : Ω) : UnitRange (avg A g w) :=
    fun i => mix_unit (A.low w i) (A.high w i) hg
  have wB (w : Ω) : UnitRange (raw B h w) := fun i => hh (B.bit w i)
  have sB : Stable A (raw B h) := by
    intro w i b
    funext j
    rw [raw, raw, hAB w i b]
  have sA : Stable B (avg A g) := by
    intro w i b
    funext j
    rw [avg, avg, hBA w i b]
  have one := debias_one A m x y hAx hAy hy he hη hη' g hg _ wB sB
  have hei : oldErrors P z (fun v => (m v).inv) y x ≤ η * Fintype.card I := by
    rw [oldErrors_inv]
    exact he
  have two := debias_one B (fun v => (m v).inv) y x hBy hBx hs hei hη hη' h hh _ wA sA
  rw [score_inv, score_inv] at two
  apply (abs_sub_le _ (score P z m (avg A g) (raw B h)) _).trans
  linarith only [one, two]


/-! ### Concrete conditional sampling model

An arbitrary sample w of the base law contains the raw data and the independent
seeds used to construct the side record z(w). Only z(w), not w, is visible to
the matching rule. Both families of public flags are conditionally independent
Bernoulli draws. The tags false and true index the A and R families respectively.
-/

section Product

variable {J : Type} [Fintype J] [DecidableEq J]

def pmass (p : J → ℝ) (v : J → Bool) := ∏ i, coin (p i) (v i)

def exchange (i : J) (s : (J → Bool) × Bool) : (J → Bool) × Bool :=
  (Function.update s.1 i s.2, s.1 i)

omit [Fintype J] in
lemma exchange_twice (i : J) : Function.Involutive (exchange i) := by
  rintro ⟨v, b⟩
  simp only [exchange, Function.update_self, Function.update_idem, Function.update_eq_self]

lemma exchange_mass (p : J → ℝ) (i : J) (v : J → Bool) (b : Bool) :
    pmass p (Function.update v i b) * coin (p i) (v i) = pmass p v * coin (p i) b := by
  have other : (∏ j ∈ univ.erase i, coin (p j) (Function.update v i b j)) =
      ∏ j ∈ univ.erase i, coin (p j) (v j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold pmass
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => coin (p j) (v j))
    (mem_univ i), Function.update_self, other]
  ring

/-- Swapping the old coordinate with an independent Bernoulli draw preserves
the product measure. The other flags and all base data are left fixed. -/
lemma product_refresh (p : J → ℝ) (i : J) (f : (J → Bool) → ℝ) :
    ∑ v, pmass p v * f v =
      ∑ v, pmass p v * mix (p i) (fun b => f (Function.update v i b)) := by
  let e := Function.Involutive.toPerm (exchange i) (exchange_twice i)
  let g (s : (J → Bool) × Bool) := pmass p s.1 * coin (p i) s.2 * f s.1
  calc
    _ = ∑ s, g s := by
      rw [Fintype.sum_prod_type]
      apply Fintype.sum_congr
      intro v
      simp only [g, Fintype.sum_bool, coin, Bool.false_eq_true, ↓reduceIte]
      ring
    _ = ∑ s, g (e s) := (Equiv.sum_comp e g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Fintype.sum_congr
      intro v
      rw [Fintype.sum_bool]
      change pmass p (Function.update v i true) * coin (p i) (v i) *
          f (Function.update v i true) +
        pmass p (Function.update v i false) * coin (p i) (v i) * f (Function.update v i false) = _
      rw [exchange_mass, exchange_mass]
      simp only [mix, coin, Bool.false_eq_true, ↓reduceIte]
      ring

end Product

abbrev Flags (I : Type) := Bool × I → Bool

structure Params (Ω I : Type) where
  prob : Ω → Bool × I → ℝ
  low : ∀ w j, 1/4 ≤ prob w j
  high : ∀ w j, prob w j ≤ 3/4

def sample (P : Law Ω) (t : Params Ω I) : Law (Ω × Flags I) where
  mass s := P.mass s.1 * pmass (t.prob s.1) s.2
  nonneg s := by
    apply mul_nonneg (P.nonneg s.1)
    apply prod_nonneg
    intro j _
    exact (coin_pos (by linarith [t.low s.1 j]) (by linarith [t.high s.1 j]) _).le
  total := by
    rw [Fintype.sum_prod_type]
    have norm (w : Ω) : ∑ v, pmass (t.prob w) v = 1 :=
      product_normalized (t.prob w) id Function.injective_id
    simp only [← mul_sum, norm, mul_one, P.total]

def record (z : Ω → Z) (s : Ω × Flags I) : Z × Flags I := (z s.1, s.2)

def refresh (P : Law Ω) (z : Ω → Z) (t : Params Ω I) (k : Bool) :
    Refresh (sample P t) (record z) I where
  bit s i := s.2 (k, i)
  theta s i := t.prob s.1 (k, i)
  set s i b := (s.1, Function.update s.2 (k, i) b)
  showSet w i b := (w.1, Function.update w.2 (k, i) b)
  low s i := t.low s.1 (k, i)
  high s i := t.high s.1 (k, i)
  set_bit s i b := Function.update_self _ _ _
  set_theta _ _ _ := rfl
  observable _ _ _ := rfl
  stationary i f := by
    unfold E
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Fintype.sum_congr
    intro w
    simp only [sample, mul_assoc, ← mul_sum]
    rw [product_refresh (t.prob w) (k, i) (fun v => f (w, v))]

lemma opposite (P : Law Ω) (z : Ω → Z) (t : Params Ω I) :
    Stable (refresh P z t false) (refresh P z t true).bit := by
  intro s i b
  funext j
  exact Function.update_of_ne (by simp : (true, j) ≠ (false, i)) b s.2

def flag (b : Bool) : ℝ := if b then 1 else 0

def rate (b : Bool) : ℝ := if b then 2/3 else 1/3

lemma flag_unit : UnitRange flag := by intro b; cases b <;> norm_num [flag]

lemma rate_unit : UnitRange rate := by intro b; cases b <;> norm_num [rate]

lemma avg_flag (a : ℝ) : mix a flag = a := by simp [mix, flag]

lemma avg_rate (a : ℝ) : mix a rate = 1/3 + a / 3 := by
  norm_num [mix, rate]
  ring


/-- Q11, inequality (29), with a smaller constant. Here eta is the paper's
eta-prime. The two substantial inputs from the earlier argument are

* the high conditional entropy of X given the public record, and
* the expected total signed prediction error implied by (26) (every omitted
  row can cost at most one).

The sizes of the finite spaces, the base law, the record function, the
conditional probabilities in [1/4,3/4], and the rule are all arbitrary.
A linear order on I is merely a numbering of the finite coordinates.
The first member of each tag pair is false for A_i and true for R_j. -/
theorem q11 [Fintype Z] [DecidableEq Z] (P : Law Ω) (z : Ω → Z) (t : Params Ω I)
    (m : Z × Flags I → Match I) (x y : Ω → I → Bool) {η : ℝ}
    (hη : 0 < η) (hη' : 3 * η ≤ 1/2)
    (hx : (1 - η) * Fintype.card I ≤
      condH (sample P t) (record z) (fun s => x s.1))
    (he : E (sample P t) (fun s => mistakes (m (record z s)) (x s.1) (y s.1))
      ≤ η * Fintype.card I) :
    |E (sample P t) (fun s => ∑ i,
        flag (s.2 (false, i)) * rate (s.2 (true, (m (record z s)).perm i))) -
      E (sample P t) (fun s => ∑ i,
        t.prob s.1 (false, i) * (1/3 + t.prob s.1 (true, (m (record z s)).perm i) / 3))| ≤
      (2 * η + bitH η + bitH (3 * η)) * Fintype.card I := by
  have hy := codeBound_of_entropy (sample P t) (record z) (fun s => x s.1)
    (D := η * Fintype.card I) (by linarith only [hx])
  have key := debias_both (refresh P z t false) (refresh P z t true) m
    (fun s => x s.1) (fun s => y s.1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (opposite P z t) (fun _ _ _ => rfl) hy he hη hη' flag rate flag_unit rate_unit
  simpa only [score, raw, avg, refresh, avg_flag, avg_rate] using key

#print axioms QGap.Resampling.q11

end QGap.Resampling

