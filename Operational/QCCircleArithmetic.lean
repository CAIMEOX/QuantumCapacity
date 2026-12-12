import Mathlib.Computability.Partrec
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-! Exact Gaussian rational calculations on pairs of triples of naturals.
Each denominator is stored with an offset of one. No reduction to lowest
terms, comparison of real numbers or choice of an encoding is needed. -/
namespace QuantumCapacity.CircleApprox

abbrev R := ℕ × ℕ × ℕ
abbrev C := R × R

noncomputable def rval (x : R) : ℝ := ((x.1 : ℝ) - x.2.1) / ((x.2.2 : ℝ) + 1)

noncomputable def cval (x : C) : ℂ := ⟨rval x.1, rval x.2⟩

def rneg (x : R) : R := (x.2.1, x.1, x.2.2)

def radd (x y : R) : R :=
  (x.1 * (y.2.2 + 1) + y.1 * (x.2.2 + 1),
   x.2.1 * (y.2.2 + 1) + y.2.1 * (x.2.2 + 1),
   x.2.2 * (y.2.2 + 1) + y.2.2)

def rmul (x y : R) : R :=
  (x.1 * y.1 + x.2.1 * y.2.1, x.2.1 * y.1 + x.1 * y.2.1,
   x.2.2 * (y.2.2 + 1) + y.2.2)

def cadd (x y : C) : C := (radd x.1 y.1, radd x.2 y.2)

def cmul (x y : C) : C :=
  (radd (rmul x.1 y.1) (rneg (rmul x.2 y.2)), radd (rmul x.1 y.2) (rmul x.2 y.1))

@[simp] theorem rval_rneg (x : R) : rval (rneg x) = -rval x := by
  simp only [rval, rneg]
  ring

private theorem denom (a b : ℕ) :
    (a:ℝ) * ((b:ℝ) + 1) + b + 1 = ((a:ℝ) + 1) * ((b:ℝ) + 1) := by ring

@[simp] theorem rval_radd (x y : R) : rval (radd x y) = rval x + rval y := by
  simp only [rval, radd, Nat.cast_add, Nat.cast_one, Nat.cast_mul, denom]
  field_simp
  ring

@[simp] theorem rval_rmul (x y : R) : rval (rmul x y) = rval x * rval y := by
  simp only [rval, rmul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, denom]
  field_simp
  ring

@[simp] theorem cval_cadd (x y : C) : cval (cadd x y) = cval x + cval y := by
  apply Complex.ext <;> simp [cval, cadd]

@[simp] theorem cval_cmul (x y : C) : cval (cmul x y) = cval x * cval y := by
  apply Complex.ext <;> simp [cval, cmul, sub_eq_add_neg]

section
open Primrec

theorem pr_rneg : Primrec rneg := (fst.comp snd).pair (fst.pair (snd.comp snd))

theorem pr_radd : Primrec₂ radd := by
  have p : Primrec (fun x : R × R => x.1.1) := fst.comp fst
  have q : Primrec (fun x : R × R => x.1.2.1) := fst.comp (snd.comp fst)
  have d : Primrec (fun x : R × R => x.1.2.2) := snd.comp (snd.comp fst)
  have p' : Primrec (fun x : R × R => x.2.1) := fst.comp snd
  have q' : Primrec (fun x : R × R => x.2.2.1) := fst.comp (snd.comp snd)
  have d' : Primrec (fun x : R × R => x.2.2.2) := snd.comp (snd.comp snd)
  exact Primrec₂.mk ((nat_add.comp (nat_mul.comp p (succ.comp d')) (nat_mul.comp p' (succ.comp d))).pair
    ((nat_add.comp (nat_mul.comp q (succ.comp d')) (nat_mul.comp q' (succ.comp d))).pair
      (nat_add.comp (nat_mul.comp d (succ.comp d')) d')))

theorem pr_rmul : Primrec₂ rmul := by
  have p : Primrec (fun x : R × R => x.1.1) := fst.comp fst
  have q : Primrec (fun x : R × R => x.1.2.1) := fst.comp (snd.comp fst)
  have d : Primrec (fun x : R × R => x.1.2.2) := snd.comp (snd.comp fst)
  have p' : Primrec (fun x : R × R => x.2.1) := fst.comp snd
  have q' : Primrec (fun x : R × R => x.2.2.1) := fst.comp (snd.comp snd)
  have d' : Primrec (fun x : R × R => x.2.2.2) := snd.comp (snd.comp snd)
  exact Primrec₂.mk ((nat_add.comp (nat_mul.comp p p') (nat_mul.comp q q')).pair
    ((nat_add.comp (nat_mul.comp q p') (nat_mul.comp p q')).pair
      (nat_add.comp (nat_mul.comp d (succ.comp d')) d')))

theorem pr_cadd : Primrec₂ cadd :=
  Primrec₂.mk ((pr_radd.comp (fst.comp fst) (fst.comp snd)).pair
    (pr_radd.comp (snd.comp fst) (snd.comp snd)))

theorem pr_cmul : Primrec₂ cmul :=
  Primrec₂.mk ((pr_radd.comp (pr_rmul.comp (fst.comp fst) (fst.comp snd))
    (pr_rneg.comp (pr_rmul.comp (snd.comp fst) (snd.comp snd)))).pair
      (pr_radd.comp (pr_rmul.comp (fst.comp fst) (snd.comp snd))
        (pr_rmul.comp (snd.comp fst) (fst.comp snd))))
end
end QuantumCapacity.CircleApprox
