import QGapSpectrumLink
import QGapFourth

/-!
# From average Shannon entropy to a common coupling, Q8.3

The first marginal is the entire original sample space. The fair copy is
independent across its coordinates, and can be correlated with that sample.
No positivity of atoms or conditioning events is required.
-/

open Finset QGapPredictor
noncomputable section
namespace QGapCoupling

variable {Ω I J Z : Type*} [Fintype Ω]

section Conditioning
variable (μ : Law Ω) (A : Ω → Bool)

private def prob (b : Bool) : ℝ := ∑ w, if A w = b then μ.wt w else 0

private theorem atom_nn (b : Bool) (w : Ω) : 0 ≤ if A w = b then μ.wt w else 0 := by
  split
  · exact μ.nonneg w
  · exact le_rfl

private theorem prob_nn (b : Bool) : 0 ≤ prob μ A b :=
  sum_nonneg fun w _ => atom_nn μ A b w

private theorem prob_true : prob μ A true = 1 - prob μ A false := by
  rw [eq_sub_iff_add_eq, prob, prob, ← sum_add_distrib, ← μ.mass]
  exact sum_congr rfl fun w _ => by cases A w <;> simp

private theorem prob_le : prob μ A false ≤ 1 :=
  sub_nonneg.mp ((prob_true μ A) ▸ prob_nn μ A true : 0 ≤ 1 - prob μ A false)

private def given (b : Bool) : Law Ω where
  wt w := if prob μ A b = 0 then μ.wt w else
    (if A w = b then μ.wt w else 0) / prob μ A b
  nonneg w := by
    split
    · exact μ.nonneg w
    · exact div_nonneg (atom_nn μ A b w) (prob_nn μ A b)
  mass := by
    by_cases h : prob μ A b = 0
    · simp only [ite_eq_left h, μ.mass]
    · simp only [ite_eq_right h, ← sum_div]
      exact div_self h

private theorem joint (b : Bool) (w : Ω) :
    prob μ A b * (given μ A b).wt w = if A w = b then μ.wt w else 0 := by
  unfold given
  dsimp only
  split
  · next h =>
      have hle : (if A w = b then μ.wt w else 0) ≤ prob μ A b :=
        single_le_sum (fun v _ => atom_nn μ A b v) (mem_univ w)
      rw [h, zero_mul]
      exact le_antisymm (atom_nn μ A b w) (hle.trans h.le)
  · next h => exact mul_div_cancel₀ _ h

private theorem branch (b : Bool) (f : Ω → ℝ) :
    prob μ A b * (given μ A b).avg f = μ.avg (fun w => if A w = b then f w else 0) := by
  rw [Law.avg, mul_sum, Law.avg]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_assoc, joint]
  split <;> simp

private theorem decompose (f : Bool → Ω → ℝ) :
    μ.avg (fun w => f (A w) w) = prob μ A false * (given μ A false).avg (f false) +
      (1 - prob μ A false) * (given μ A true).avg (f true) := by
  rw [← prob_true, branch, branch, ← μ.avg_add]
  congr 1
  funext w
  cases A w <;> simp

private theorem fixed (b : Bool) (hb : prob μ A b ≠ 0) (g : Bool → ℝ) :
    (given μ A b).avg (fun w => g (A w)) = g b := by
  apply mul_left_cancel₀ hb
  conv_rhs => rw [← (given μ A b).avg_const (g b)]
  rw [branch, branch]
  congr 1
  funext w
  split
  · next h => rw [h]
  · rfl

end Conditioning

section Entropy

variable (μ : Law Ω) (X : Ω → I → Bool)

private def cell (s : Finset I) (w : Ω) : ℝ :=
  μ.avg (fun v => if ∀ j ∈ s, X v j = X w j then 1 else 0)

private def deficit (s : Finset I) : ℝ :=
  s.card * Real.log 2 + μ.avg (fun w => Real.log (cell μ X s w))

private theorem cell_pos {w : Ω} (hw : μ.wt w ≠ 0) (s : Finset I) :
    0 < cell μ X s w := by
  have h : ∀ v, 0 ≤ μ.wt v * (if ∀ j ∈ s, X v j = X w j then (1 : ℝ) else 0) := by
    intro v
    exact mul_nonneg (μ.nonneg v) (by split <;> norm_num)
  have hw' := single_le_sum (fun v _ => h v) (mem_univ w)
  simp only [ite_true, implies_true, mul_one] at hw'
  exact lt_of_lt_of_le (lt_of_le_of_ne (μ.nonneg w) (Ne.symm hw)) hw'

private theorem deficit_empty : deficit μ X ∅ = 0 := by
  simp [deficit, cell, Law.avg_const]

variable [DecidableEq I]

private theorem cell_insert (i : I) (s : Finset I) (w : Ω) :
    cell μ X (insert i s) w = prob μ (fun v => X v i) (X w i) *
      cell (given μ (fun v => X v i) (X w i)) X s w := by
  unfold cell
  rw [branch]
  congr 1
  funext v
  simp only [forall_mem_insert]
  by_cases h : X v i = X w i <;> simp [h]

private theorem deficit_insert {i : I} {s : Finset I} (hi : i ∉ s) :
    let A := fun w => X w i
    let r := prob μ A false
    deficit μ X (insert i s) = Real.log 2 - Real.binEntropy r +
      r * deficit (given μ A false) X s + (1-r) * deficit (given μ A true) X s := by
  let A := fun w => X w i
  let f := fun b w => Real.log (prob μ A b) + Real.log (cell (given μ A b) X s w)
  have h : μ.avg (fun w => Real.log (cell μ X (insert i s) w)) = μ.avg (fun w => f (A w) w) := by
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : μ.wt w = 0
    · simp [hw]
    have hp := (cell_pos μ X hw (insert i s)).ne'
    dsimp only
    rw [cell_insert] at hp ⊢
    rw [Real.log_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)]
  dsimp only
  unfold deficit
  rw [h, decompose μ A f, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
  simp only [f, Law.avg_add, Law.avg_const, prob_true, Real.binEntropy, Real.log_inv, A]
  ring

variable [Fintype I]

/-- Shannon entropy in bits, computed from the full distribution of the bit vector. -/
def entropy : ℝ :=
  -(∑ b : I → Bool, let r := ∑ w with X w = b, μ.wt w; r * Real.log r) / Real.log 2

private theorem deficit_full : deficit μ X univ =
    Real.log 2 * (Fintype.card I - entropy μ X) := by
  have e (w : Ω) : cell μ X univ w = ∑ v with X v = X w, μ.wt v := by
    simp only [cell, Law.avg, mem_univ, forall_const, ← funext_iff, mul_ite, mul_one,
      mul_zero, sum_filter]
  have h : μ.avg (fun w => Real.log (cell μ X univ w)) =
      ∑ b : I → Bool, (∑ w with X w = b, μ.wt w) * Real.log (∑ w with X w = b, μ.wt w) := by
    rw [Law.avg, ← sum_fiberwise univ X]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun w hw => ?_
    simp only [e w, (mem_filter.mp hw).2]
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [deficit, h, card_univ, entropy, mul_sub, mul_div_cancel₀ _ hl]
  ring

end Entropy

section Mix
variable {B C : Type*} [Fintype B] [Fintype C]

private theorem avg_scale (μ : Law Ω) (f : Ω → ℝ) (c : ℝ) :
    μ.avg (fun w => f w * c) = μ.avg f * c := by
  simp only [Law.avg, ← mul_assoc, sum_mul]

private def mix (μ : Law Ω) (p : Ω → Law B) (f : Ω → B → C) : Law C := by
  classical
  refine ⟨fun c => μ.avg (fun w => (p w).avg (fun v => if f w v = c then 1 else 0)), ?_, ?_⟩
  · exact fun _ => μ.avg_nonneg fun w => (p w).avg_nonneg fun _ => by split <;> norm_num
  · rw [← μ.avg_sum (fun c w => (p w).avg (fun v => if f w v = c then 1 else 0))]
    conv_rhs => rw [← μ.avg_const 1]
    congr 1
    funext w
    rw [← (p w).avg_sum (fun c v => if f w v = c then 1 else 0)]
    simp [Law.avg_const]

private theorem avg_mix (μ : Law Ω) (p : Ω → Law B) (f : Ω → B → C) (g : C → ℝ) :
    (mix μ p f).avg g = μ.avg (fun w => (p w).avg (fun v => g (f w v))) := by
  classical
  rw [Law.avg]
  simp only [mix, ← avg_scale]
  rw [← μ.avg_sum (fun c w => (p w).avg (fun v => (if f w v = c then 1 else 0) * g c))]
  congr 1
  funext w
  rw [← (p w).avg_sum (fun c v => (if f w v = c then 1 else 0) * g c)]
  simp

private def fair (I : Type*) [Fintype I] [DecidableEq I] : Law (I → Bool) where
  wt _ := (Fintype.card (I → Bool) : ℝ)⁻¹
  nonneg _ := by positivity
  mass := by
    have h : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by positivity
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

variable [Fintype I] [DecidableEq I]

private theorem fair_update (i : I) (g : (I → Bool) → ℝ) :
    ((fair I).avg (fun x => g (Function.update x i false)) +
     (fair I).avg (fun x => g (Function.update x i true))) / 2 = (fair I).avg g := by
  let flip := fun x : I → Bool => Function.update x i (!(x i))
  have inv : Function.Involutive flip := by
    intro x
    ext j
    by_cases h : j = i <;> simp [flip, h]
  have he : (fair I).avg (fun x => g (flip x)) = (fair I).avg g :=
    Fintype.sum_equiv (inv.toPerm _) _ _ (fun _ => rfl)
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0), mul_two]
  calc
    _ = (fair I).avg g + (fair I).avg (fun x => g (flip x)) := by
      rw [← Law.avg_add, ← Law.avg_add]
      congr 1
      funext x
      have h : Function.update x i (x i) = x := Function.update_eq_self i x
      cases e : x i <;> rw [e] at h <;> simp [flip, e, h, add_comm]
    _ = _ := by rw [he]

end Mix

section Binary
variable {r : ℝ}

private def binary (hr : 0 ≤ r) (hr' : r ≤ 1) : Law (Bool × Bool) where
  wt t := match t with
    | (false, false) => min r (1/2)
    | (false, true) => r - min r (1/2)
    | (true, false) => 1/2 - min r (1/2)
    | (true, true) => 1/2 - r + min r (1/2)
  nonneg := by
    rintro ⟨a,b⟩
    cases a <;> cases b
    · exact le_min hr (by norm_num)
    · exact sub_nonneg.mpr (min_le_left ..)
    · exact sub_nonneg.mpr (min_le_right ..)
    · dsimp only
      rcases le_total r (1/2) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  mass := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    ring

variable (hr : 0 ≤ r) (hr' : r ≤ 1)

private theorem binary_left (g : Bool → ℝ) :
    (binary hr hr').avg (fun t => g t.1) = r*g false + (1-r)*g true := by
  simp only [Law.avg, binary, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private theorem binary_right (g : Bool → ℝ) :
    (binary hr hr').avg (fun t => g t.2) = (g false + g true)/2 := by
  simp only [Law.avg, binary, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private theorem binary_cost :
    (binary hr hr').avg (fun t => loss (sign t.1) (sign t.2)) = |r-1/2| := by
  norm_num [Law.avg, binary, Fintype.sum_prod_type, Fintype.sum_bool, loss, sign]
  rcases le_total r (1/2) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private theorem binary_support (μ : Law Ω) (A : Ω → Bool) (t : Bool × Bool)
    (ht : (binary (prob_nn μ A false) (prob_le μ A)).wt t ≠ 0) : prob μ A t.1 ≠ 0 := by
  intro h
  apply ht
  rcases t with ⟨a,b⟩
  cases a
  · change prob μ A false = 0 at h
    cases b <;> norm_num [binary, h]
  · change prob μ A true = 0 at h
    rw [prob_true] at h
    have e : prob μ A false = 1 := by linarith
    cases b <;> norm_num [binary, e]

include hr hr' in
private theorem pinsker : 2*(r-1/2)^2 ≤ Real.log 2 - Real.binEntropy r := by
  have hx : |1 - 2*r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := QGapFourth.loss_lower hx
  rw [QGapFourth.loss, show (1 - (1 - 2*r))/2 = r by ring] at h
  linarith only [h, show 0 ≤ (1-2*r)^4 by positivity]

end Binary

variable [Fintype I] [DecidableEq I]

/-- Mismatch probability of a single coordinate of a joint law. -/
def gap (X : Ω → I → Bool) (q : Law (Ω × (I → Bool))) (i : I) :=
  q.avg fun t => loss (sign (X t.1 i)) (sign (t.2 i))

private theorem weighted_square {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (a b : ℝ) :
    (r*a+(1-r)*b)^2 ≤ r*a^2+(1-r)*b^2 := by
  linarith only [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr')) (sq_nonneg (a-b))]

private theorem couple_aux (μ : Law Ω) (X : Ω → I → Bool) (s : Finset I) :
    ∃ q : Law (Ω × (I → Bool)),
      (∀ g, q.avg (fun t => g t.1) = μ.avg g) ∧
      (∀ g, q.avg (fun t => g t.2) = (fair I).avg g) ∧
      2*(∑ j ∈ s, gap X q j ^ 2) ≤ deficit μ X s := by
  induction s using Finset.induction_on generalizing μ with
  | empty =>
    refine ⟨mix μ (fun _ => fair I) Prod.mk, ?_, ?_, ?_⟩
    · intro g; simp only [avg_mix, Law.avg_const]
    · intro g; simp only [avg_mix, Law.avg_const]
    · simp [deficit_empty]
  | @insert i s hi ih =>
    let A := fun w => X w i
    let r := prob μ A false
    have hr : 0 ≤ r := prob_nn _ _ _
    have hr' : r ≤ 1 := prob_le _ _
    choose q hq using fun b => ih (given μ A b)
    let k := binary hr hr'
    let p := mix k (fun t => q t.1)
      (fun t v => (v.1, Function.update v.2 i t.2))
    have eval (g : Ω × (I → Bool) → ℝ) : p.avg g =
        k.avg (fun t => (q t.1).avg (fun v => g (v.1, Function.update v.2 i t.2))) :=
      avg_mix ..
    refine ⟨p, ?_, ?_, ?_⟩
    · intro g
      rw [eval, binary_left hr hr' (fun b => (q b).avg (fun v => g v.1)),
        (hq false).1, (hq true).1]
      exact (decompose μ A (fun _ => g)).symm
    · intro g
      rw [eval]
      calc
        _ = k.avg (fun t => (fair I).avg (fun x => g (Function.update x i t.2))) := by
          congr 1
          funext t
          exact (hq _).2.1 (fun x => g (Function.update x i t.2))
        _ = _ := (binary_right hr hr' (fun b => (fair I).avg (fun x =>
          g (Function.update x i b)))).trans (fair_update i g)
    · have head : gap X p i = |r-1/2| := by
        rw [gap, eval, ← binary_cost hr hr']
        refine sum_congr rfl fun t _ => ?_
        by_cases ht : k.wt t = 0
        · change k.wt t * _ = k.wt t * _
          simp only [ht, zero_mul]
        simp only [Function.update_self]
        rw [(hq t.1).1 (fun w => loss (sign (X w i)) (sign (t.2))),
          fixed μ A t.1 (binary_support μ A t ht) (fun b => loss (sign b) (sign t.2))]
      have tail (j : I) (hj : j ∈ s) :
          gap X p j ^ 2 ≤ r*gap X (q false) j ^ 2 + (1-r)*gap X (q true) j ^ 2 := by
        have hji : j ≠ i := by rintro rfl; contradiction
        have he : gap X p j = r*gap X (q false) j + (1-r)*gap X (q true) j := by
          rw [gap, eval]
          simp only [Function.update_of_ne hji]
          exact binary_left hr hr' (fun b => gap X (q b) j)
        rw [he]
        exact weighted_square hr hr' _ _
      have ht := sum_le_sum tail
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at ht
      rw [sum_insert hi, head, sq_abs, deficit_insert μ X hi]
      change _ ≤ Real.log 2 - Real.binEntropy r + r * deficit (given μ A false) X s +
        (1-r) * deficit (given μ A true) X s
      linarith only [ht, pinsker hr hr', mul_le_mul_of_nonneg_left (hq false).2.2 hr,
        mul_le_mul_of_nonneg_left (hq true).2.2 (sub_nonneg.mpr hr')]

private theorem fair_center (i : I) : (fair I).avg (fun x => sign (x i)) = 0 := by
  rw [← fair_update i]
  norm_num [Law.avg_const, sign]

private theorem fair_is_uniform {q : Law (Ω × (I → Bool))}
    (hq : ∀ g, q.avg (fun t => g t.2) = (fair I).avg g) : q.Uniform Prod.snd := by
  intro b
  have h := hq (fun x => if x = b then 1 else 0)
  simpa [Law.avg, mul_ite, sum_filter, fair] using h

private theorem bias_sq (μ : Law Ω) (X : Ω → I → Bool) (q : Law (Ω × (I → Bool)))
    (hμ : ∀ g, q.avg (fun t => g t.1) = μ.avg g)
    (hq : ∀ g, q.avg (fun t => g t.2) = (fair I).avg g) (i : I) :
    (μ.avg (fun w => sign (X w i)))^2 ≤ 4 * gap X q i ^ 2 := by
  let a := fun t : Ω × (I → Bool) => sign (X t.1 i)
  have le (x y : Bool) : sign x - sign y ≤ 2*loss (sign x) (sign y) ∧
      sign y - sign x ≤ 2*loss (sign x) (sign y) := by
    cases x <;> cases y <;> norm_num [sign, loss]
  have h₁ := q.avg_mono fun t => (le (X t.1 i) (t.2 i)).1
  have h₂ := q.avg_mono fun t => (le (X t.1 i) (t.2 i)).2
  rw [q.avg_sub, q.avg_mul, hq (fun x => sign (x i)), fair_center, sub_zero] at h₁
  rw [q.avg_sub, q.avg_mul, hq (fun x => sign (x i)), fair_center, zero_sub] at h₂
  have h : |q.avg a| ≤ 2 * gap X q i := abs_le.mpr ⟨neg_le.mp h₂, h₁⟩
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, show (2:ℝ)^2 = 4 by norm_num] at he
  rw [← hμ (fun w => sign (X w i))]
  exact he

/-- The extension preserves the expectation of every old observable. -/
structure Coupling (μ : Law Ω) (I : Type*) [Fintype I] [DecidableEq I] where
  joint : Law (Ω × (I → Bool))
  left : ∀ g, joint.avg (fun t => g t.1) = μ.avg g
  uniform : joint.Uniform Prod.snd

/-- Finite transport bound with squared coordinate costs and simultaneous bias bound. -/
theorem couple (μ : Law Ω) (X : Ω → I → Bool) :
    ∃ q : Coupling μ I,
      2*(∑ i, gap X q.joint i ^ 2) ≤ Real.log 2 * (Fintype.card I - entropy μ X) ∧
      (∑ i, (μ.avg (fun w => sign (X w i)))^2) ≤
        2 * Real.log 2 * (Fintype.card I - entropy μ X) := by
  obtain ⟨q,hl,hr,hc⟩ := couple_aux μ X univ
  rw [deficit_full] at hc
  refine ⟨⟨q, hl, fair_is_uniform hr⟩, hc, ?_⟩
  have h := sum_le_sum (s := univ) (fun i _ => bias_sq μ X q hl hr i)
  rw [← mul_sum] at h
  linarith only [h,hc]

omit [DecidableEq I] in
private theorem sum_sq {N : ℝ} (hsize : (Fintype.card I : ℝ) ≤ N) (f : I → ℝ) :
    (∑ i, f i)^2 ≤ N * ∑ i, f i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right hsize (sum_nonneg fun _ _ => sq_nonneg _))

/-- The entropy hypothesis and both output budgets are averages over the record.
The original space and the unread coordinates can depend on the record. -/
theorem couple_records [Fintype Z] {O A : Z → Type*} [∀ z, Fintype (O z)]
    [∀ z, Fintype (A z)] [∀ z, DecidableEq (A z)]
    (ν : Law Z) (μ : ∀ z, Law (O z)) (X : ∀ z, O z → A z → Bool)
    {N z₀ : ℝ} (hn : 0 < N) (hsize : ∀ z, (Fintype.card (A z) : ℝ) ≤ N)
    (hent : ν.avg (fun z => Fintype.card (A z) - entropy (μ z) (X z)) ≤ z₀*N) :
    ∃ q : ∀ z, Coupling (μ z) (A z),
      ν.avg (fun z => ∑ i, gap (X z) (q z).joint i) ≤ √(Real.log 2*z₀/2)*N ∧
      ν.avg (fun z => ∑ i, ((μ z).avg (fun w => sign (X z w i)))^2) ≤
        2*Real.log 2*z₀*N := by
  choose q hq using fun z => couple (μ z) (X z)
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := mul_le_mul_of_nonneg_left hent hlog.le
  refine ⟨q, ?_, ?_⟩
  · let f := fun z => gap (X z) (q z).joint
    have hcs := ν.cs (fun _ => 1) (fun z => ∑ i, f z i)
    simp only [one_mul, one_pow, ν.avg_const] at hcs
    have hsum := ν.avg_mono (fun z => sum_sq (hsize z) (f z))
    rw [ν.avg_mul] at hsum
    have hg := ν.avg_mono (fun z => (hq z).1)
    rw [ν.avg_mul, ν.avg_mul] at hg
    have hcost : ν.avg (fun z => ∑ i, f z i ^ 2) ≤ (Real.log 2*z₀/2)*N := by
      unfold f
      linarith only [hg, he]
    have hz := nonneg_of_mul_nonneg_left ((ν.avg_nonneg fun z =>
      sum_nonneg fun i _ => sq_nonneg (f z i)).trans hcost) hn
    have ht := hcs.trans (hsum.trans (mul_le_mul_of_nonneg_left hcost hn.le))
    have hsq : N * (Real.log 2*z₀/2*N) = (√(Real.log 2*z₀/2)*N)^2 := by
      rw [mul_pow, Real.sq_sqrt hz]; ring
    exact le_of_sq_le_sq (ht.trans_eq hsq) (by positivity)
  · have hb := ν.avg_mono (fun z => (hq z).2)
    rw [ν.avg_mul] at hb
    linarith only [hb, he]

#print axioms couple
#print axioms couple_records
end QGapCoupling

namespace QGapSpectrum
open QGapCoupling
variable {Ω I J : Type*} [Fintype Ω]

namespace Slice
variable (p : Slice Ω I J)

def bits (w : Ω) (i : I) : Bool := decide (p.original w i = 1)

theorem sign_bits (w : Ω) (i : I) : sign (p.bits w i) = p.original w i := by
  rcases p.hx w i with hx | hx <;> norm_num [bits, sign, hx]

variable [Fintype I] [DecidableEq I]

/-- Conditional entropy deficit of the unread rows, measured in bits. -/
def bitDeficit : ℝ := Fintype.card I - entropy p.μ.toPredictor p.bits

variable (q : Coupling p.μ.toPredictor I)

private def extend : Slice (Ω × (I → Bool)) I J where
  μ := ⟨q.joint.wt, q.joint.nonneg, q.joint.mass⟩
  original t := p.original t.1
  Y j t := p.Y j t.1
  hx t := p.hx t.1
  hy j t := p.hy j t.1

private theorem extend_a (i : I) : (p.extend q).a i = p.a i :=
  q.left (fun w => p.original w i)

private theorem extend_y (j : J) : (p.extend q).μ.avg ((p.extend q).Y j) = p.μ.avg (p.Y j) :=
  q.left (p.Y j)

private theorem extend_A : (p.extend q).A = p.A := by
  ext i k
  rw [A_entry, A_entry, extend_a, extend_a]
  exact q.left (fun w => (p.original w i - p.a i) * (p.original w k - p.a k))

private theorem extend_B : (p.extend q).B = p.B := by
  ext j k
  rw [B_entry, B_entry, extend_y, extend_y]
  exact q.left (fun w => (p.Y j w - p.μ.avg (p.Y j)) * (p.Y k w - p.μ.avg (p.Y k)))

private theorem extend_L : (p.extend q).L = p.L := by
  ext i j
  rw [L_entry, L_entry, extend_a, extend_y]
  exact q.left (fun w => (p.original w i - p.a i) * (p.Y j w - p.μ.avg (p.Y j)))

variable [Fintype J] [DecidableEq J]

private theorem extend_cost (ρ γ : ℝ) :
    ((p.extend q).attach Prod.snd q.uniform ρ γ).coupling = ∑ i, gap p.bits q.joint i := by
  simp only [gap, sign_bits]
  rfl

omit [Fintype J] [DecidableEq J] in
private theorem extend_bias : (∑ i, ((p.extend q).a i)^2) =
    ∑ i, (p.μ.toPredictor.avg (fun w => sign (p.bits w i)))^2 := by
  simp only [extend_a, sign_bits]
  rfl

end Slice

/-- Partial correspondence with bounded multiplicity. Its data refer only to
the unread row and column sets, with no access to a hidden sample. -/
structure Correspondence (I J : Type*) [DecidableEq I] [Fintype J] (K : ℝ) where
  keep : J → Prop
  dec : DecidablePred keep
  pick : {j // keep j} → I
  a : {j // keep j} → ℝ
  signs : ∀ j, a j = 1 ∨ a j = -1
  count : letI := dec
          ∀ i, ((univ.filter (fun j => pick j = i)).card : ℝ) ≤ 4*K

namespace Correspondence
variable [Fintype I] [DecidableEq I] [Fintype J] {K : ℝ}

/-- Omitted columns plus expected errors under the original conditional law. -/
def total (t : Correspondence I J K) (p : Slice Ω I J) (N : ℝ) :=
  letI := t.dec
  N - Fintype.card {j // t.keep j} +
    ∑ j : {j // t.keep j}, p.μ.avg (fun w => loss (p.Y j w) (t.a j * p.original w (t.pick j)))

private def extract {p : QGapPredictor.Slice Ω I J} (t : p.Assignment K) :
    Correspondence I J K where
  keep j := p.mse j ≤ 1/10000
  dec := fun _ => inferInstance
  pick := t.pick
  a := t.a
  signs := t.ha
  count := t.count

private theorem total_extract [DecidableEq J] (p : Slice Ω I J)
    (q : Coupling p.μ.toPredictor I) (ρ γ N : ℝ)
    (t : ((p.extend q).attach Prod.snd q.uniform ρ γ).Assignment K) :
    (extract t).total p N = ((p.extend q).attach Prod.snd q.uniform ρ γ).total t N := by
  unfold total QGapPredictor.Slice.total
  dsimp only [extract]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact (q.left (fun w => loss (p.Y j w) (t.a j * p.original w (t.pick j)))).symm

end Correspondence

/-- Equation (21) on the original probability spaces. The only entropy input
is the mean Shannon deficit. The fair extension and bias estimates are derived. -/
theorem round_spectrum_entropy {Z : Type*} [Fintype Z]
    {O I J : Z → Type*} [∀ z, Fintype (O z)]
    [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)]
    [∀ z, Fintype (J z)] [∀ z, DecidableEq (J z)]
    (ν : Law Z) (p : ∀ z, Slice (O z) (I z) (J z))
    {N ρ γ U_A U_B E_L z₀ : ℝ}
    (hn : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ : 0 < γ)
    (hEL : 0 ≤ E_L) (hsize : ∀ z, (Fintype.card (J z) : ℝ) ≤ N)
    (hrows : ∀ z, (Fintype.card (I z) : ℝ) ≤ N)
    (hA : ν.avg (fun z => f2 (off (p z).A)) ≤ U_A*N)
    (hB : ν.avg (fun z => f2 (off (p z).B)) ≤ U_B*N)
    (hL : N*(1-E_L) ≤ ν.avg (fun z => f2 (p z).L))
    (hmask : ν.avg (fun z => N - Fintype.card (J z)) ≤ 2*ρ*N)
    (hent : ν.avg (fun z => (p z).bitDeficit) ≤ z₀*N) :
    let K := (1+ρ)/√γ
    let w₀ := √(Real.log 2*z₀/2)
    let D := 2*(D₀ ρ γ U_A U_B E_L+ρ) + 4*K*(4*w₀ + 2*Real.log 2*z₀)
    ∃ t : ∀ z, Correspondence (I z) (J z) K,
      ν.avg (fun z => (t z).total (p z) N) / N ≤ 2*ρ + 10000*D + 4*√D + 4*K*w₀ := by
  obtain ⟨q,hc,hb⟩ := couple_records ν.toPredictor (fun z => (p z).μ.toPredictor)
    (fun z => (p z).bits) (z₀ := z₀) hn hrows hent
  obtain ⟨t,ht⟩ := round_spectrum ν (fun z => (p z).extend (q z)) (fun _ => Prod.snd)
    (fun z => (q z).uniform) (U_A := U_A) (U_B := U_B) (w₀ := √(Real.log 2*z₀/2))
    (Λ := Real.log 2) (z₀ := z₀) hn hρ hρ1 hγ hEL hsize
    (by simp only [Slice.extend_A]; exact hA) (by simp only [Slice.extend_B]; exact hB)
    (by simp only [Slice.extend_L]; exact hL) hmask
    (by simp only [Slice.extend_cost]; exact hc) (by simp only [Slice.extend_bias]; exact hb)
  refine ⟨fun z => Correspondence.extract (t z), ?_⟩
  simp only [Correspondence.total_extract]
  exact ht

#print axioms round_spectrum_entropy
end QGapSpectrum
