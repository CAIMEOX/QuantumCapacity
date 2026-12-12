import QGapCompilerAlgebraic
import Mathlib.Computability.Partrec

/-! Closed, exact expressions for algebraic Choi entries. A node is a
tag and two natural numbers. In the recursive operations both children
are strictly smaller codes. There are no variables, programs, or oracles
in this input syntax. Inverse and real square root are totalized at zero
as in the field and real APIs of Mathlib. -/
namespace QuantumCapacity
abbrev ScalarCode := ℕ
namespace ScalarCode

def node (op a b : ℕ) : ℕ := Nat.pair op (Nat.pair a b) + 1

noncomputable def rootOfUnity (d k : ℕ) : ℂ :=
  ZMod.stdAddChar (k : ZMod (d+1))

noncomputable def applyOp (op a b : ℕ) (x y : ℂ) : ℂ :=
  match op with
  | 0 => a
  | 1 => x + y
  | 2 => x - y
  | 3 => x * y
  | 4 => x⁻¹
  | 5 => star x
  | 6 => (Real.sqrt x.re : ℂ)
  | _ => rootOfUnity a b

private theorem smaller₁ (n : ℕ) : n.unpair.2.unpair.1 < n + 1 :=
  Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
private theorem smaller₂ (n : ℕ) : n.unpair.2.unpair.2 < n + 1 :=
  Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

noncomputable def value : ScalarCode → ℂ
  | 0 => 0
  | n + 1 => applyOp n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2
      (value n.unpair.2.unpair.1) (value n.unpair.2.unpair.2)
termination_by x => x
decreasing_by
  · exact smaller₁ n
  · exact smaller₂ n

@[simp] theorem value_zero : value 0 = 0 := by rw [value]

theorem value_node (op a b : ℕ) :
    value (node op a b) = applyOp op a b (value a) (value b) := by
  rw [node, value, Nat.unpair_pair]
  simp only [Nat.unpair_pair]

theorem alg_sqrt {x : ℂ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (Real.sqrt x.re : ℂ) := by
  by_cases h : 0 ≤ x.re
  · apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [← Complex.ofReal_pow, Real.sq_sqrt h, Complex.re_eq_add_conj, div_eq_mul_inv]
    have ht : IsAlgebraic ℚ (2:ℂ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
    exact (hx.add (QGapCompiler.alg_conj hx)).mul ht.inv
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), Complex.ofReal_zero]
    exact isAlgebraic_zero

theorem algebraic (s : ScalarCode) : IsAlgebraic ℚ (value s) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    cases s with
    | zero => rw [value_zero]; exact isAlgebraic_zero
    | succ n =>
      have hx := ih _ (smaller₁ n)
      have hy := ih _ (smaller₂ n)
      rw [value]
      unfold applyOp
      split
      · exact isAlgebraic_natCast _
      · exact hx.add hy
      · exact hx.sub hy
      · exact hx.mul hy
      · exact hx.inv
      · exact QGapCompiler.alg_conj hx
      · exact alg_sqrt hx
      · exact QGapCompiler.alg_std _

theorem node_primrec {α : Type} [Primcodable α] (op : ℕ)
    {a b : α → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun i => node op (a i) (b i)) :=
  Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const op) (Primrec₂.natPair.comp ha hb))

#print axioms algebraic
end ScalarCode
end QuantumCapacity
