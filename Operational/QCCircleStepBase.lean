import QCCircle

/-! Common precision schedule for the two arguments of a scalar expression. -/
namespace QuantumCapacity.CircleApprox

abbrev StepData := ℕ × ℕ × ℕ × ℕ × ℕ × C × C

def refine (H n : ℕ) : ℕ := 64 * (H + 1) ^ 2 * (n + 1) ^ 2

theorem pr_refine : Primrec₂ refine := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  open Primrec in
    exact Primrec₂.mk <| nat_mul.comp
      (nat_mul.comp (const 64) (pow.comp (succ.comp fst) (const 2)))
      (pow.comp (succ.comp snd) (const 2))

theorem le_refine (H n : ℕ) : n ≤ refine H n := by
  unfold refine
  exact (show n ≤ (n + 1) ^ 2 by nlinarith).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem refine_mono {H H' n n' : ℕ} (hH : H ≤ H') (hn : n ≤ n') :
    refine H n ≤ refine H' n' := by
  unfold refine
  gcongr

def StepSpec (step : StepData → C) : Prop :=
  ∀ (op a b H n : ℕ) (u v : C) (x y : ℂ),
    1 ≤ H → ‖x‖ ≤ (H:ℝ) → ‖y‖ ≤ (H:ℝ) → (x ≠ 0 → 1 ≤ (H:ℝ) * ‖x‖) →
    ‖cval u - x‖ ≤ 1 / ((refine H n : ℝ)+1) →
    ‖cval v - y‖ ≤ 1 / ((refine H n : ℝ)+1) →
    ‖cval (step (op,a,b,H,n,u,v)) - ScalarCode.applyOp op a b x y‖ ≤ 1 / ((n:ℝ)+1)

end QuantumCapacity.CircleApprox
