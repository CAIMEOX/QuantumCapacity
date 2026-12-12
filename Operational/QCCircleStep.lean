import QCCircleError

/-! A single primitive recursive evaluator for all scalar opcodes.
The only information about the exact children needed by the algorithm
is the supplied bound and the two rational approximations. -/

namespace QuantumCapacity.CircleApprox

private def stepWith (phase : (ℕ × ℕ) × ℕ → C) (op a b H n : ℕ) (u v : C) : C :=
  if op = 0 then creal (rnat a)
  else if op = 1 then cadd u v
  else if op = 2 then cadd u (cneg v)
  else if op = 3 then cmul u v
  else if op = 4 then guardedInv H u
  else if op = 5 then cstar u
  else if op = 6 then creal (grid u.1 (2*n+1))
  else phase ((a,b),n)

private def evaluator (phase : (ℕ × ℕ) × ℕ → C) (p : StepData) : C :=
  stepWith phase p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2

open Primrec in
private theorem evaluator_prim {phase : (ℕ × ℕ) × ℕ → C} (hr : Primrec phase) :
    Primrec (evaluator phase) := by
  have op : Primrec (fun p : StepData => p.1) := fst
  have a : Primrec (fun p : StepData => p.2.1) := fst.comp snd
  have b : Primrec (fun p : StepData => p.2.2.1) := fst.comp (snd.comp snd)
  have H : Primrec (fun p : StepData => p.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have n : Primrec (fun p : StepData => p.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have uv : Primrec (fun p : StepData => p.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have u := fst.comp uv
  have v := snd.comp uv
  unfold evaluator stepWith
  refine Primrec.ite (Primrec.eq.comp op (const 0)) (pr_creal.comp (pr_rnat.comp a)) ?_
  refine Primrec.ite (Primrec.eq.comp op (const 1)) (pr_cadd.comp u v) ?_
  refine Primrec.ite (Primrec.eq.comp op (const 2)) (pr_cadd.comp u (pr_cneg.comp v)) ?_
  refine Primrec.ite (Primrec.eq.comp op (const 3)) (pr_cmul.comp u v) ?_
  refine Primrec.ite (Primrec.eq.comp op (const 4)) (pr_guardedInv.comp H u) ?_
  refine Primrec.ite (Primrec.eq.comp op (const 5)) (pr_cstar.comp u) ?_
  refine Primrec.ite (Primrec.eq.comp op (const 6)) ?_ (hr.comp ((a.pair b).pair n))
  exact pr_creal.comp (pr_grid.comp (fst.comp u) (succ.comp (nat_mul.comp (const 2) n)))

theorem step_approximation : ∃ step : StepData → C, Primrec step ∧ StepSpec step := by
  obtain ⟨phase,hr,he⟩ := root_approximation
  refine ⟨evaluator phase,evaluator_prim hr,?_⟩
  intro op a b H n u v x y _hH hx hy hsep hu hv
  change ‖cval (stepWith phase op a b H n u v) - ScalarCode.applyOp op a b x y‖ ≤ eps n
  match op with
  | 0 =>
    change ‖cval (creal (rnat a)) - (a:ℂ)‖ ≤ eps n
    simpa using (eps_pos n).le
  | 1 =>
    change ‖cval (cadd u v) - (x+y)‖ ≤ eps n
    rw [cval_cadd, add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hu hv).trans (double_budget H n))
  | 2 =>
    change ‖cval (cadd u (cneg v)) - (x-y)‖ ≤ eps n
    rw [cval_cadd, cval_cneg, ← sub_eq_add_neg, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add hu hv).trans (double_budget H n))
  | 3 =>
    change ‖cval (cmul u v) - (x*y)‖ ≤ eps n
    rw [cval_cmul]
    exact product_bound hx hy hu hv
  | 4 => exact inverse_bound hsep hu
  | 5 =>
    change ‖cval (cstar u) - star x‖ ≤ eps n
    rw [cval_cstar, ← star_sub, norm_star]
    exact hu.trans (eps_anti (le_refine H n))
  | 6 => exact sqrt_bound (H:=H) hu
  | _ + 7 => exact he a b n

#print axioms step_approximation
end QuantumCapacity.CircleApprox
