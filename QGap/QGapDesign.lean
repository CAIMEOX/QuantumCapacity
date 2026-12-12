import QGapProjection
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Algebraic.Basic

/-!
# A finite measurement design for (37) of Q15

For arbitrary M = D L, randomly permute the coordinates of a D by L
grid. With probability 1 / (M + 1) use one column of the grid, uniformly
chosen. Otherwise use one flat vector in each row, with independent
fourth-root phases. All probabilities are implemented by one uniform
finite outcome type. The weights in this file are the reference weights
w of (37), before the measurement is applied to the input state.
-/

noncomputable section
open Finset Complex QGapProjection
open scoped ComplexConjugate

namespace QGapDesign

section Mean

variable {A B : Type*} [Fintype A] [Fintype B]

def avg (f : A → ℂ) := (Fintype.card A : ℂ)⁻¹ * ∑ x, f x

lemma avg_const [Nonempty A] (z : ℂ) : avg (fun _ : A => z) = z := by
  have ha : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ ha]

lemma avg_prod (f : A × B → ℂ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv,
    ← mul_sum, mul_assoc]

lemma avg_option (f : Option A → ℂ) (z : ℂ) (h : ∀ x, f (some x) = z) :
    avg f = ((Fintype.card A : ℂ) + 1)⁻¹ * (f none + Fintype.card A * z) := by
  simp [avg, Fintype.card_option, Fintype.sum_option, h]

lemma avg_mul (f : A → ℂ) (c : ℂ) :
    avg (fun a => f a * c) = avg f * c := by
  rw [avg, avg, ← sum_mul, mul_assoc]

lemma avg_sum (f : A → B → ℂ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  unfold avg
  rw [sum_comm, mul_sum]

lemma avg_perm (e : Equiv.Perm A) (f : A → ℂ) :
    avg (fun a => f (e a)) = avg f := by
  rw [avg, avg, Equiv.sum_comp e f]

lemma avg_zero_of_rotate (e : Equiv.Perm A) (f : A → ℂ) (c : ℂ) (hc : c ≠ 1)
    (h : ∀ a, f (e a) = f a * c) : avg f = 0 := by
  have t := avg_perm e f
  simp_rw [h, avg_mul] at t
  by_contra hn
  exact hc (mul_left_cancel₀ hn (t.trans (mul_one _).symm))

end Mean

section Phases

def root : Fin 4 → ℂ
  | 0 => 1
  | 1 => I
  | 2 => -1
  | _ => -I

lemma root_unit (j : Fin 4) : conj (root j) * root j = 1 := by
  fin_cases j <;> simp [root, conj_I, I_mul_I]

lemma root_pow (j : Fin 4) : root j ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  fin_cases j <;> simp [root, pow_two, I_mul_I]

lemma root_next (j : Fin 4) : root (j + 1) = root j * I := by
  fin_cases j
  · change I = 1 * I
    simp
  · change -1 = I * I
    rw [I_mul_I]
  · change -I = -1 * I
    simp
  · change 1 = -I * I
    simp [I_mul_I]

variable {C : Type*} [DecidableEq C]

abbrev Phases (C : Type*) := C → Fin 4

def rotate (x : C) : Equiv.Perm (Phases C) :=
  Equiv.piCongrRight (fun y => if y = x then Equiv.addRight (1 : Fin 4)
                                     else Equiv.refl _)

lemma rotate_self (z : Phases C) (x : C) :
    root (rotate x z x) = root (z x) * I := by
  simp [rotate, Pi.map, root_next]

lemma rotate_away (z : Phases C) {x y : C} (h : y ≠ x) :
    rotate x z y = z y := by
  simp [rotate, Pi.map, h]

def phase (z : Phases C) (x y : C) := conj (root (z x)) * root (z y)

omit [DecidableEq C] in
lemma phase_self (z : Phases C) (x : C) : phase z x x = 1 := root_unit _

omit [DecidableEq C] in
lemma phase_chain (z : Phases C) (x y u : C) :
    phase z x y * phase z u x = phase z u y := by
  unfold phase
  calc
    _ = (conj (root (z x)) * root (z x)) * (conj (root (z u)) * root (z y)) := by ring
    _ = _ := by rw [root_unit, one_mul]

lemma phase_rotate (z : Phases C) {x y : C} (h : x ≠ y) :
    phase (rotate x z) x y = phase z x y * (-I) := by
  rw [phase, phase, rotate_self, rotate_away z (Ne.symm h), map_mul, conj_I]
  ring

lemma neg_i_ne_one : -I ≠ 1 := by
  intro h
  simpa using congrArg Complex.re h

variable [Fintype C]

lemma phase_avg (x y : C) :
    avg (fun z => phase z x y) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp only [phase_self, avg_const, ite_true]
  · simp only [h, ite_false]
    exact avg_zero_of_rotate (rotate x) _ _ neg_i_ne_one (fun z => phase_rotate z h)

/-- Cyclic order four is needed to kill the unreversed repeated pair. -/
lemma phase_second (x y u v : C) :
    avg (fun z => phase z x y * phase z u v) =
      if (x = y ∧ u = v) ∨ (x = v ∧ u = y) then 1 else 0 := by
  by_cases hxy : x = y
  · subst y
    simp only [phase_self, one_mul, phase_avg, true_and]
    by_cases huv : u = v
    · simp [huv]
    · have h : ¬ (x = v ∧ u = x) := fun he => huv (he.2.trans he.1)
      simp [h, huv]
  by_cases hxv : x = v
  · subst v
    simp [phase_chain, phase_avg, hxy]
  simp only [hxy, hxv, false_and, or_self, ite_false]
  by_cases hxu : x = u
  · subst u
    apply avg_zero_of_rotate (rotate x) _ (-1) (by norm_num)
    intro z
    rw [phase_rotate z hxy, phase_rotate z hxv]
    calc
      _ = phase z x y * phase z x v * (I * I) := by ring
      _ = _ := by rw [I_mul_I]
  · apply avg_zero_of_rotate (rotate x) _ _ neg_i_ne_one
    intro z
    have e : phase (rotate x z) u v = phase z u v := by
      rw [phase, phase, rotate_away z (Ne.symm hxu), rotate_away z (Ne.symm hxv)]
    rw [phase_rotate z hxy, e]
    ring

end Phases

section Collision

variable {C : Type*} [Fintype C] [DecidableEq C]
  {A : Type*} [DecidableEq A]

/-- A uniform permutation makes the partner of a fixed point uniform
among the other points. Count the partners in the same fiber. -/
lemma collision (f : C → A) (n : ℂ)
    (h : ∀ x, (∑ z, if f x = f z then (1 : ℂ) else 0) = n)
    {x y : C} (hxy : x ≠ y) (hm : (Fintype.card C : ℂ) - 1 ≠ 0) :
    avg (fun σ : Equiv.Perm C => if f (σ x) = f (σ y) then 1 else 0) =
      (n - 1) / (Fintype.card C - 1 : ℂ) := by
  let T := fun z (σ : Equiv.Perm C) => if f (σ x) = f (σ z) then (1 : ℂ) else 0
  have pair (z : C) (he : z ≠ x) : avg (T z) = avg (T y) := by
    have sw : Equiv.swap y z x = x := Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm he)
    have t := avg_perm (Equiv.mulRight (Equiv.swap y z)) (T y)
    simpa [T, Equiv.Perm.mul_apply, sw] using t
  have count (σ : Equiv.Perm C) : (∑ z, T z σ) = n := by
    exact (Equiv.sum_comp σ (fun r => if f (σ x) = f r then (1 : ℂ) else 0)).trans (h (σ x))
  have total : (∑ z, avg (T z)) = n := by
    have he := avg_sum (fun σ z => T z σ)
    simpa only [count, avg_const] using he.symm
  have split (z : C) : avg (T z) =
      (if z = x then 1 - avg (T y) else 0) + avg (T y) := by
    by_cases he : z = x
    · subst z
      simp [T, avg_const]
    · simp [he, pair z he]
  rw [sum_congr rfl (fun z _ => split z)] at total
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul] at total
  apply (eq_div_iff hm).mpr
  change avg (T y) * _ = _
  linear_combination total

variable {Y J : Type*} [Fintype Y] [Fintype J] [DecidableEq Y] [DecidableEq J]

omit [DecidableEq C] [DecidableEq J] in
lemma fst_count (e : C ≃ Y × J) (x : C) :
    (∑ z, if (e x).1 = (e z).1 then (1 : ℂ) else 0) = Fintype.card J := by
  have t := e.sum_comp (fun z => if (e x).1 = z.1 then (1 : ℂ) else 0)
  rw [t, Fintype.sum_prod_type_right]
  simp

omit [DecidableEq C] [DecidableEq Y] in
lemma snd_count (e : C ≃ Y × J) (x : C) :
    (∑ z, if (e x).2 = (e z).2 then (1 : ℂ) else 0) = Fintype.card Y := by
  have t := e.sum_comp (fun z => if (e x).2 = z.2 then (1 : ℂ) else 0)
  rw [t, Fintype.sum_prod_type]
  simp

end Collision

section Rows

variable {C Y J : Type*} [Fintype J]

def scale (J : Type*) [Fintype J] : ℂ :=
  ((Real.sqrt ((Fintype.card J : ℝ)⁻¹) : ℝ) : ℂ)

lemma scale_sq : scale J * scale J = (Fintype.card J : ℂ)⁻¹ := by
  rw [scale, ← ofReal_mul, ← pow_two, Real.sq_sqrt (by positivity), ofReal_inv,
    ofReal_natCast]

lemma scale_conj : conj (scale J) = scale J := conj_ofReal _

lemma scale_algebraic : IsAlgebraic ℚ (scale J) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [pow_two, scale_sq]
  exact (isAlgebraic_natCast _).inv

lemma root_algebraic (j : Fin 4) : IsAlgebraic ℚ (root j) := by
  apply IsAlgebraic.of_pow (n := 4) (by decide)
  rw [root_pow]
  exact isAlgebraic_one

variable [DecidableEq Y] [DecidableEq J]

def basisRow (e : C ≃ Y × J) (j : J) (i : Y) (x : C) : ℂ :=
  if e x = (i,j) then 1 else 0

def flatRow (e : C ≃ Y × J) (z : Phases C) (i : Y) (x : C) : ℂ :=
  if (e x).1 = i then root (z x) * scale J else 0

def rowOrth [Fintype C] (W : Y → C → ℂ) :=
  ∀ i k, (∑ x, W i x * conj (W k x)) = if i = k then 1 else 0

def gram [Fintype Y] (J : Type*) [Fintype J] (W : Y → C → ℂ) (x y : C) :=
  (Fintype.card J : ℂ) * ∑ r, conj (W r x) * W r y

variable [Fintype C]

omit [Fintype J] [Fintype C] in
lemma basis_orth_helper (e : C ≃ Y × J) (j : J) (i k : Y) (x : C) :
    basisRow e j i x * conj (basisRow e j k x) =
     if e x = (i,j) then (if i = k then 1 else 0) else 0 := by
  by_cases he : e x = (i,j) <;> simp [basisRow, he]

lemma basis_orth [Fintype Y] (e : C ≃ Y × J) (j : J) : rowOrth (basisRow e j) := by
  intro i k
  simp_rw [basis_orth_helper]
  have h := e.sum_comp (fun z => if z = (i,j) then (if i = k then (1 : ℂ) else 0) else 0)
  rw [h]
  simp

omit [DecidableEq J] [Fintype C] in
lemma flat_orth_helper (e : C ≃ Y × J) (z : Phases C) (i k : Y) (x : C) :
    flatRow e z i x * conj (flatRow e z k x) =
      if (e x).1 = i then (if i = k then (Fintype.card J : ℂ)⁻¹ else 0) else 0 := by
  by_cases he : (e x).1 = i
  · by_cases hik : i = k
    · subst k
      simp only [flatRow, he, ite_true, map_mul, scale_conj]
      calc
        _ = (conj (root (z x)) * root (z x)) * (scale J * scale J) := by ring
        _ = _ := by rw [root_unit, one_mul, scale_sq]
    · simp [flatRow, he, hik]
  · simp [flatRow, he]

omit [DecidableEq J] in
lemma flat_orth [Fintype Y] [Nonempty J] (e : C ≃ Y × J) (z : Phases C) :
    rowOrth (flatRow e z) := by
  intro i k
  simp_rw [flat_orth_helper]
  have h := e.sum_comp (fun w =>
    if w.1 = i then (if i = k then (Fintype.card J : ℂ)⁻¹ else 0) else 0)
  rw [h, Fintype.sum_prod_type_right]
  have hj : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hik : i = k <;> simp [hik, hj]

variable [Fintype Y] [DecidableEq C]

omit [Fintype C] in
lemma basis_gram (e : C ≃ Y × J) (j : J) (x y : C) :
    gram J (basisRow e j) x y =
      if x = y then (if (e x).2 = j then (Fintype.card J : ℂ) else 0) else 0 := by
  unfold gram
  rw [sum_eq_single ((e x).1)]
  · by_cases he : (e x).2 = j
    · have hx : e x = ((e x).1,j) := Prod.ext rfl he
      rw [basisRow, basisRow, ← hx]
      simp [he, e.injective.eq_iff, eq_comm]
    · have hx : e x ≠ ((e x).1,j) := fun h => he (congrArg Prod.snd h)
      simp [basisRow, hx, he]
  · intro i _ hi
    have hx : e x ≠ (i,j) := fun h => hi (congrArg Prod.fst h).symm
    simp [basisRow, hx]
  · simp

omit [Fintype C] [DecidableEq C] [DecidableEq J] in
lemma flat_gram [Nonempty J] (e : C ≃ Y × J) (z : Phases C) (x y : C) :
    gram J (flatRow e z) x y =
      phase z x y * (if (e x).1 = (e y).1 then 1 else 0) := by
  unfold gram
  rw [sum_eq_single ((e x).1)]
  · by_cases he : (e x).1 = (e y).1
    · simp only [flatRow, he, ite_true, map_mul, scale_conj, mul_one]
      have hj : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      calc
        _ = phase z x y * ((Fintype.card J : ℂ) * (scale J * scale J)) := by
          unfold phase
          ring
        _ = _ := by rw [scale_sq, mul_inv_cancel₀ hj, mul_one]
    · simp [flatRow, he, Ne.symm he]
  · intro i _ hi
    simp [flatRow, Ne.symm hi]
  · simp

end Rows

section Moments

variable {C Y J : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
    [Fintype J] [DecidableEq J] [Nonempty J]

omit [Fintype C] in
lemma basis_first (e : C ≃ Y × J) (x y : C) :
    avg (fun j => gram J (basisRow e j) x y) = if x = y then 1 else 0 := by
  simp_rw [basis_gram]
  have hj : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h : x = y <;> simp [h, avg, hj]

omit [DecidableEq J] in
lemma flat_first (e : C ≃ Y × J) (x y : C) :
    avg (fun z => gram J (flatRow e z) x y) = if x = y then 1 else 0 := by
  simp_rw [flat_gram]
  rw [avg_mul, phase_avg]
  by_cases h : x = y <;> simp [h]

omit [Fintype C] in
lemma basis_second (e : C ≃ Y × J) (x y u v : C) :
    avg (fun j => gram J (basisRow e j) x y * gram J (basisRow e j) u v) =
    if x = y ∧ u = v then
      (if (e x).2 = (e u).2 then 1 else 0) * (Fintype.card J : ℂ) else 0 := by
  simp_rw [basis_gram]
  have hj : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h : x = y
  · by_cases k : u = v
    · simp only [h, k, ite_true, and_self, avg, ite_mul, zero_mul, sum_ite_eq, mem_univ]
      by_cases hm : (e y).2 = (e v).2 <;> simp [hm, eq_comm, hj]
    · simp [k, avg_const]
  · simp [h, avg_const]

omit [DecidableEq J] in
lemma flat_second (e : C ≃ Y × J) (x y u v : C) :
    avg (fun z => gram J (flatRow e z) x y * gram J (flatRow e z) u v) =
    if x = y ∧ u = v then 1 else
      if x = v ∧ u = y then (if (e x).1 = (e y).1 then 1 else 0) else 0 := by
  simp_rw [flat_gram, mul_mul_mul_comm (phase _ x y) _ (phase _ u v) _]
  rw [avg_mul, phase_second]
  by_cases h : x = y ∧ u = v
  · rcases h with ⟨rfl,rfl⟩
    simp
  by_cases k : x = v ∧ u = y
  · rcases k with ⟨rfl,rfl⟩
    simp only [ite_eq_right h]
    by_cases he : (e x).1 = (e u).1 <;> simp [he, eq_comm]
  · simp [h,k]

/-- Uniform bijection onto the grid, followed by a uniform choice of column. -/
lemma basis_twirl (e : C ≃ Y × J) (x y u v : C)
    (hm : (Fintype.card C : ℂ) - 1 ≠ 0) :
    avg (fun σ : Equiv.Perm C => avg (fun j =>
      gram J (basisRow (σ.trans e) j) x y * gram J (basisRow (σ.trans e) j) u v)) =
    if x = y ∧ u = v then
      (if x = u then 1 else (Fintype.card Y - 1 : ℂ) / (Fintype.card C - 1 : ℂ)) *
        (Fintype.card J : ℂ) else 0 := by
  simp_rw [basis_second]
  by_cases h : x = y ∧ u = v
  · simp only [ite_eq_left h, Equiv.trans_apply]
    by_cases he : x = u
    · subst u
      simp [avg_const]
    · rw [avg_mul, ite_eq_right he]
      exact congrArg (fun r : ℂ => r * (Fintype.card J : ℂ))
        (collision (fun w => (e w).2) _ (snd_count e) he hm)
  · simp [h, avg_const]

omit [DecidableEq J] in
lemma flat_twirl (e : C ≃ Y × J) (x y u v : C)
    (hm : (Fintype.card C : ℂ) - 1 ≠ 0) :
    avg (fun σ : Equiv.Perm C => avg (fun z =>
      gram J (flatRow (σ.trans e) z) x y * gram J (flatRow (σ.trans e) z) u v)) =
    if x = y ∧ u = v then 1 else
      if x = v ∧ u = y then (Fintype.card J - 1 : ℂ) / (Fintype.card C - 1 : ℂ)
      else 0 := by
  simp_rw [flat_second]
  by_cases h : x = y ∧ u = v
  · simp [h, avg_const]
  by_cases k : x = v ∧ u = y
  · have he : x ≠ y := fun hxy => h ⟨hxy,k.2.trans (hxy.symm.trans k.1)⟩
    simp only [ite_eq_right h, ite_eq_left k, Equiv.trans_apply]
    exact collision (fun w => (e w).1) _ (fst_count e) he hm
  · simp [h, k, avg_const]

end Moments

section Design

variable {C Y J : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
    [Fintype J] [DecidableEq J]

abbrev Outcome (C J : Type*) := Option C × Equiv.Perm C × J × Phases C

def weight {A : Type*} [Fintype A] (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

def rows (e : C ≃ Y × J) : Outcome C J → Y → C → ℂ
  | (none, σ, j, _) => basisRow (σ.trans e) j
  | (some _, σ, _, z) => flatRow (σ.trans e) z

omit [Fintype C] [Fintype Y] [DecidableEq C] in
lemma rows_algebraic (e : C ≃ Y × J) (o : Outcome C J) (i : Y) (x : C) :
    IsAlgebraic ℚ (rows e o i x) := by
  rcases o with ⟨_|t,σ,j,z⟩
  · simp only [rows, basisRow]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  · simp only [rows, flatRow]
    split_ifs
    · exact (root_algebraic _).mul scale_algebraic
    · exact isAlgebraic_zero

variable [Nonempty J]

omit [DecidableEq C] in
lemma rows_orth (e : C ≃ Y × J) (o : Outcome C J) : rowOrth (rows e o) := by
  rcases o with ⟨_|t,σ,j,z⟩
  · exact basis_orth _ _
  · exact flat_orth _ _

omit [Fintype Y] in
lemma average_rows (e : C ≃ Y × J) (f : (Y → C → ℂ) → ℂ) :
    (∑ o : Outcome C J, (weight o : ℂ) * f (rows e o)) =
    ((Fintype.card C : ℂ) + 1)⁻¹ *
    (avg (fun σ : Equiv.Perm C => avg (fun j => f (basisRow (σ.trans e) j))) +
     (Fintype.card C : ℂ) *
     avg (fun σ : Equiv.Perm C => avg (fun z => f (flatRow (σ.trans e) z)))) := by
  simp only [weight, ofReal_inv, ofReal_natCast, ← mul_sum]
  change avg (fun o : Outcome C J => f (rows e o)) = _
  rw [avg_prod]
  rw [avg_option _ (avg (fun σ : Equiv.Perm C =>
    avg (fun z => f (flatRow (σ.trans e) z))))]
  · simp_rw [avg_prod, rows, avg_const]
  · intro t
    simp_rw [avg_prod, rows, avg_const]

omit [Fintype C] [DecidableEq C] [Nonempty J] in
lemma row_P (e : C ≃ Y × J) (o : Outcome C J) (x y : C) :
    P (Fintype.card J) (rows e) o x y = gram J (rows e o) x y := by
  rw [P, gram, ofReal_natCast]

lemma card_add_one (C : Type*) [Fintype C] : (Fintype.card C : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (Nat.succ_ne_zero (Fintype.card C))

theorem first (e : C ≃ Y × J) : First weight (rows e) (Fintype.card J) := by
  intro x y
  simp_rw [row_P]
  rw [average_rows e (fun W => gram J W x y)]
  simp_rw [basis_first, flat_first, avg_const]
  rw [← one_add_mul, add_comm (1 : ℂ), inv_mul_cancel_left₀ (card_add_one C)]

#print axioms first

lemma mix_coefficients {M D L : ℝ} (hd : D ≠ 0) (hM : M = D * L)
    (hm : (M : ℂ) - 1 ≠ 0) (hp : (M : ℂ) + 1 ≠ 0) :
    ((M : ℂ) + 1)⁻¹ * ((L : ℂ) + M) = alpha M D + (beta M D : ℂ) ∧
    ((M : ℂ) + 1)⁻¹ * (((D : ℂ) - 1) / (M - 1) * L + M) = alpha M D ∧
    ((M : ℂ) + 1)⁻¹ * ((M : ℂ) * ((L - 1 : ℂ) / (M - 1))) = beta M D := by
  have hd' : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd
  subst M
  simp only [alpha, beta, ofReal_div, ofReal_mul, ofReal_sub, ofReal_one, ofReal_pow] at *
  rw [show ((D : ℂ) * L)^2 - 1 = (D * (L : ℂ) - 1) * (D * (L : ℂ) + 1) by ring]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem second [Nonempty Y] (e : C ≃ Y × J) (hL : 2 ≤ Fintype.card J) :
    Second weight (rows e) (Fintype.card J)
      (alpha (Fintype.card C) (Fintype.card Y)) (beta (Fintype.card C) (Fintype.card Y)) := by
  have hC : Fintype.card C = Fintype.card Y * Fintype.card J :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hc : 1 < Fintype.card C := by
    rw [hC]
    exact lt_of_lt_of_le (show 1 < Fintype.card J from hL)
      (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have hm : (Fintype.card C : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hc.ne')
  have hd : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have eqs := mix_coefficients (M := Fintype.card C) (L := Fintype.card J) hd
    (by exact_mod_cast hC) (by simpa only [ofReal_natCast] using hm)
    (by simpa only [ofReal_natCast] using card_add_one C)
  simp only [ofReal_natCast] at eqs
  obtain ⟨same, diag, swap⟩ := eqs
  intro x y u v
  simp_rw [row_P]
  rw [average_rows e (fun W => gram J W x y * gram J W u v),
    basis_twirl e x y u v hm, flat_twirl e x y u v hm]
  by_cases h : x = y ∧ u = v
  · rcases h with ⟨rfl,rfl⟩
    by_cases he : x = u
    · subst u
      simpa using same
    · simpa [he] using diag
  by_cases k : x = v ∧ u = y
  · simpa only [ite_eq_right h, ite_eq_left k, zero_add] using swap
  · simp [h,k]

#print axioms second

end Design

section Existence

variable {C Y : Type*} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]

lemma weight_rational {A : Type*} [Fintype A] (o : A) :
    weight o = (((Fintype.card A : ℚ)⁻¹ : ℚ) : ℝ) := by
  simp [weight]

lemma weight_total (A : Type*) [Fintype A] [Nonempty A] :
    (∑ o : A, weight o) = 1 := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [weight, hn]

lemma outcome_card (C : Type*) [Fintype C] [DecidableEq C] (L : ℕ) :
    Fintype.card (Outcome C (Fin L)) =
      (Fintype.card C + 1) * ((Fintype.card C).factorial * (L * 4 ^ Fintype.card C)) := by
  simp [Outcome, Phases, Fintype.card_perm]

/-- Supply the exact moment assumptions for QGapProjection.q15_entropy and
QGapProjection.q16_entropy, with actual coisometries, algebraic entries and
uniform rational weights. C can in particular be the product H × K. -/
theorem finite_design [Nonempty Y] (L : ℕ) (hL : 2 ≤ L)
    (hM : Fintype.card C = Fintype.card Y * L) :
    ∃ W : Outcome C (Fin L) → Y → C → ℂ,
      (∀ o, rowOrth (W o)) ∧
      (∀ o i x, IsAlgebraic ℚ (W o i x)) ∧
      (∀ o : Outcome C (Fin L), 0 ≤ weight o) ∧
      (∑ o : Outcome C (Fin L), weight o) = 1 ∧
      First weight W L ∧
      Second weight W L (alpha (Fintype.card C) (Fintype.card Y))
                        (beta (Fintype.card C) (Fintype.card Y)) := by
  let : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  let e : C ≃ Y × Fin L := Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, hM])
  refine ⟨rows e, rows_orth e, rows_algebraic e, fun _ => ?_, weight_total _, ?_, ?_⟩
  · unfold weight
    positivity
  · simpa only [Fintype.card_fin] using first e
  · simpa only [Fintype.card_fin] using second e (by simpa only [Fintype.card_fin] using hL)

#print axioms finite_design

end Existence
end QGapDesign

