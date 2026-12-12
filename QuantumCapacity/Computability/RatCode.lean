import QuantumCapacity.Computability.Lists
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact rational arithmetic on signed numerator pairs. A third natural
stores one less than the denominator, so no malformed triple occurs.
Computations do not require reduction to coprime terms. -/
namespace QuantumCapacity.Effective

variable {ι A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

theorem Track.primitive {f : A → B} (h : Track (id : A → A) f) : Primrec f := by
  obtain ⟨F,hF,e⟩ := h
  exact hF.of_eq e

theorem Track.primitive₂ {f : A → B → C}
    (h : Track (id : A × B → A × B) (fun p => f p.1 p.2)) : Primrec₂ f := h.primitive

abbrev RatCode := ℕ × ℕ × ℕ

namespace RatCode

def value (a : RatCode) := ((a.1:ℚ) - a.2.1) / ((a.2.2:ℚ) + 1)
def den (a : RatCode) := a.2.2 + 1
def mk (x y d : ℕ) : RatCode := (x, y, d-1)
def zero : RatCode := (0,0,0)
def one : RatCode := (1,0,0)
def flip (a : RatCode) : RatCode := (a.2.1,a.1,a.2.2)
def plus (a b : RatCode) : RatCode :=
  mk (a.1 * den b + b.1 * den a) (a.2.1 * den b + b.2.1 * den a) (den a * den b)
def times (a b : RatCode) : RatCode :=
  mk (a.1 * b.1 + a.2.1 * b.2.1) (a.1 * b.2.1 + a.2.1 * b.1) (den a * den b)
def recip (a : RatCode) : RatCode :=
  if a.2.1 < a.1 then mk (den a) 0 (a.1 - a.2.1)
  else if a.1 < a.2.1 then mk 0 (den a) (a.2.1 - a.1)
  else zero
def below (a b : RatCode) :=
  a.1 * den b + b.2.1 * den a ≤ b.1 * den a + a.2.1 * den b
def floorNat (a : RatCode) := (a.1 - a.2.1) / den a
def ceilNat (a : RatCode) := (a.1 - a.2.1 + a.2.2) / den a

theorem den_pos (a : RatCode) : 0 < den a := Nat.succ_pos _

theorem value_mk (x y : ℕ) {d : ℕ} (h : 0 < d) :
    value (mk x y d) = ((x:ℚ)-y) / d := by
  simp only [value,mk,← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h]

theorem value_eq (a : RatCode) : value a = ((a.1:ℚ) - a.2.1) / den a := by
  simp [value, den]

theorem value_zero : value zero = 0 := by norm_num [zero,value]
theorem value_one : value one = 1 := by norm_num [one,value]

theorem value_surj (q : ℚ) : ∃ a, value a = q := by
  refine ⟨mk q.num.toNat (-q.num).toNat q.den, ?_⟩
  rw [value_mk _ _ q.den_pos]
  have h : (q.num.toNat:ℚ) - ((-q.num).toNat:ℚ) = (q.num:ℚ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg q.num
  rw [h,Rat.num_div_den]

theorem value_flip (a : RatCode) : value (flip a) = -value a := by
  simp only [value, flip, ← neg_sub (a.1:ℚ) a.2.1, neg_div]

theorem value_plus (a b : RatCode) : value (plus a b) = value a + value b := by
  rw [plus, value_mk _ _ (Nat.mul_pos (den_pos a) (den_pos b)), value_eq a, value_eq b]
  have h₁ : (0:ℚ) < den a := by exact_mod_cast den_pos a
  have h₂ : (0:ℚ) < den b := by exact_mod_cast den_pos b
  push_cast
  field_simp
  ring

theorem value_times (a b : RatCode) : value (times a b) = value a * value b := by
  rw [times,value_mk _ _ (Nat.mul_pos (den_pos a) (den_pos b)), value_eq a, value_eq b, div_mul_div_comm]
  push_cast
  ring

theorem value_recip (a : RatCode) : value (recip a) = (value a)⁻¹ := by
  rw [value_eq a, inv_div,recip]
  split
  · next h =>
    rw [value_mk _ _ (Nat.sub_pos_of_lt h), Nat.cast_zero, sub_zero, Nat.cast_sub h.le]
  split
  · next h =>
    rw [value_mk _ _ (Nat.sub_pos_of_lt h), Nat.cast_zero, zero_sub, Nat.cast_sub h.le,
      ← neg_sub (a.1:ℚ) a.2.1,neg_div_neg_eq]
  · have he : a.1 = a.2.1 := by omega
    simp [value_zero, he]

theorem below_iff (a b : RatCode) : below a b ↔ value a ≤ value b := by
  have h₁ : (0:ℚ) < den a := by exact_mod_cast den_pos a
  have h₂ : (0:ℚ) < den b := by exact_mod_cast den_pos b
  rw [below,value_eq,value_eq,div_le_div_iff₀ h₁ h₂,sub_mul,sub_mul,sub_le_iff_le_add,
    sub_add_eq_add_sub,le_sub_iff_add_le]
  norm_cast

theorem floor_correct (a : RatCode) : floorNat a = ⌊value a⌋₊ := by
  have hp : (0:ℚ) < den a := by exact_mod_cast den_pos a
  rw [value_eq,floorNat]
  by_cases h : a.2.1 ≤ a.1
  · apply Eq.symm
    have hd : (0:ℚ) ≤ (a.1:ℚ) - a.2.1 := sub_nonneg.mpr (by exact_mod_cast h)
    rw [Nat.floor_eq_iff (div_nonneg hd hp.le), le_div_iff₀ hp, div_lt_iff₀ hp]
    have h₁ := Nat.div_mul_le_self (a.1-a.2.1) (den a)
    have h₂ := Nat.lt_mul_div_succ (a.1-a.2.1) (den_pos a)
    rw [mul_comm (den a)] at h₂
    rw [← Nat.cast_sub h]
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · have h' := (not_le.mp h).le
    rw [Nat.sub_eq_zero_of_le h', Nat.zero_div, Nat.floor_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h')) hp.le)]

theorem ceil_correct (a : RatCode) : ceilNat a = ⌈value a⌉₊ := by
  have hp : (0:ℚ) < den a := by exact_mod_cast den_pos a
  apply eq_of_forall_ge_iff
  intro n
  rw [ceilNat, Nat.div_le_iff_le_mul (den_pos a), Nat.ceil_le, value_eq,
    div_le_iff₀ hp, sub_le_iff_le_add]
  have he : n * den a + den a - 1 = n * den a + a.2.2 := by unfold den; omega
  rw [he, Nat.add_le_add_iff_right, Nat.sub_le_iff_le_add]
  norm_cast

theorem prim_flip : Primrec flip :=
  (Primrec.fst.comp Primrec.snd).pair (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))

theorem prim_plus : Primrec₂ plus := by
  apply Track.primitive₂
  have p := Track.input (id : RatCode × RatCode → RatCode × RatCode)
  have a := p.fst
  have b := p.snd
  have u := a.snd.snd.succ
  have v := b.snd.snd.succ
  exact ((a.fst.mul v).add (b.fst.mul u)).pair
    (((a.snd.fst.mul v).add (b.snd.fst.mul u)).pair ((u.mul v).sub (.const 1)))

theorem prim_times : Primrec₂ times := by
  apply Track.primitive₂
  have p := Track.input (id : RatCode × RatCode → RatCode × RatCode)
  have a := p.fst
  have b := p.snd
  exact ((a.fst.mul b.fst).add (a.snd.fst.mul b.snd.fst)).pair
    (((a.fst.mul b.snd.fst).add (a.snd.fst.mul b.fst)).pair
      ((a.snd.snd.succ.mul b.snd.snd.succ).sub (.const 1)))

theorem prim_recip : Primrec recip := by
  apply Track.primitive
  have a := Track.input (id : RatCode → RatCode)
  have u := a.fst
  have v := a.snd.fst
  have d := a.snd.snd.succ
  exact (v.lt u).ite (d.pair ((Track.const 0).pair ((u.sub v).sub (.const 1))))
    ((u.lt v).ite ((Track.const 0).pair (d.pair ((v.sub u).sub (.const 1)))) (.const zero))

theorem prim_floor : Primrec floorNat :=
  by
  apply Track.primitive
  have a := Track.input (id : RatCode → RatCode)
  exact (a.fst.sub a.snd.fst).div a.snd.snd.succ

theorem prim_ceil : Primrec ceilNat := by
  apply Track.primitive
  have a := Track.input (id : RatCode → RatCode)
  exact ((a.fst.sub a.snd.fst).add a.snd.snd).div a.snd.snd.succ

end RatCode
end QuantumCapacity.Effective
