import QCHigh
import QCCircleStep
import Mathlib.Data.List.GetD

/-! Primitive recursive evaluation of the original closed expression codes.

For input (s,n), all entries 0 through s use one common height cap. The
precision parameter at entry i is obtained by applying the one-step
refinement s-i times to n. Each dependency points to a strictly smaller
entry and therefore gets at least one extra refinement. The table only
stores Gaussian rationals. -/

namespace QuantumCapacity.ScalarCode
open CircleApprox

private def cap : ℕ → ℕ
  | 0 => height 0
  | s+1 => max (cap s) (height (s+1))

private theorem cap_pr : Primrec cap := by
  have h : Primrec₂ (fun s h => max h (height (s+1))) :=
    Primrec₂.mk (Primrec.nat_max.comp Primrec.snd
      (height_primrec.comp (Primrec.succ.comp Primrec.fst)))
  apply (Primrec.nat_rec₁ (height 0) h).of_eq
  intro s
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg (fun h => max h (height (s+1))) ih

private theorem cap_mono : Monotone cap :=
  monotone_nat_of_le_succ (fun s => by rw [cap]; exact le_max_left _ _)

private theorem height_le_cap {i s : ℕ} (h : i ≤ s) : height i ≤ cap s := by
  apply le_trans _ (cap_mono h)
  cases i with
  | zero => exact le_rfl
  | succ i => rw [cap]; exact le_max_right _ _

private theorem cap_spec {i s : ℕ} (h : i ≤ s) :
    1 ≤ cap s ∧ ‖value i‖ ≤ (cap s : ℝ) ∧
      (value i ≠ 0 → 1 ≤ (cap s : ℝ) * ‖value i‖) := by
  obtain ⟨h₁,h₂,h₃⟩ := height_spec i
  have hu := height_le_cap h
  have hv : (height i : ℝ) ≤ cap s := Nat.cast_le.mpr hu
  exact ⟨h₁.trans hu, h₂.trans hv, fun hne =>
    (h₃ hne).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))⟩

private def schedule (p : ℕ × ℕ) : ℕ → ℕ
  | 0 => p.2
  | j+1 => CircleApprox.refine (cap p.1) (schedule p j)

open Primrec in
private theorem schedule_pr : Primrec₂ schedule := by
  have h : Primrec₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) => CircleApprox.refine (cap p.1) q.2) :=
    Primrec₂.mk (pr_refine.comp (cap_pr.comp (fst.comp fst)) (snd.comp snd))
  apply (Primrec.nat_rec snd h).of_eq
  intro p j
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (CircleApprox.refine (cap p.1)) ih

private def precision (p : ℕ × ℕ) (i : ℕ) := schedule p (p.1 - i)

open Primrec in
private theorem precision_pr : Primrec₂ precision :=
  Primrec₂.mk (schedule_pr.comp fst (nat_sub.comp (fst.comp fst) snd))

private theorem precision_child (p : ℕ × ℕ) {i k : ℕ} (hi : i < k) (hk : k ≤ p.1) :
    CircleApprox.refine (cap p.1) (precision p k) ≤ precision p i := by
  have hm : Monotone (schedule p) :=
    monotone_nat_of_le_succ (fun j => by rw [schedule]; exact le_refine _ _)
  exact hm (show p.1 - k + 1 ≤ p.1 - i by omega)

private def z : C := creal (rnat 0)

private def extendTable (step : StepData → C) (p : ℕ × ℕ) (u : ℕ × List C) : List C :=
  let a := u.1.unpair.2.unpair.1
  let b := u.1.unpair.2.unpair.2
  u.2 ++ [step (u.1.unpair.1, a, b, cap p.1, precision p (u.1+1),
    u.2.getD a z, u.2.getD b z)]

private def table (step : StepData → C) (p : ℕ × ℕ) : ℕ → List C
  | 0 => [z]
  | j+1 => extendTable step p (j, table step p j)

open Primrec in
private theorem extendTable_pr {step : StepData → C} (h : Primrec step) :
    Primrec₂ (extendTable step) := by
  let D := (ℕ × ℕ) × ℕ × List C
  have ha : Primrec (fun d : D => d.2.1.unpair.2.unpair.1) :=
    fst.comp (unpair.comp (snd.comp (unpair.comp (fst.comp snd))))
  have hb : Primrec (fun d : D => d.2.1.unpair.2.unpair.2) :=
    snd.comp (unpair.comp (snd.comp (unpair.comp (fst.comp snd))))
  have op : Primrec (fun d : D => d.2.1.unpair.1) := fst.comp (unpair.comp (fst.comp snd))
  have hi : Primrec (fun d : D => cap d.1.1) := cap_pr.comp (fst.comp fst)
  have hp : Primrec (fun d : D => precision d.1 (d.2.1 + 1)) :=
    precision_pr.comp fst (succ.comp (fst.comp snd))
  have hl : Primrec (fun d : D => d.2.2) := snd.comp snd
  have hu := (list_getD z).comp hl ha
  have hv := (list_getD z).comp hl hb
  have he := h.comp (op.pair (ha.pair (hb.pair (hi.pair (hp.pair (hu.pair hv))))))
  exact Primrec₂.mk (list_append.comp hl (list_cons.comp he (const [])))

private theorem table_pr {step : StepData → C} (h : Primrec step) : Primrec₂ (table step) := by
  apply (Primrec.nat_rec (Primrec.const [z]) (extendTable_pr h)).of_eq
  intro p j
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun t => extendTable step p (j,t)) ih

private theorem table_length (step : StepData → C) (p : ℕ × ℕ) (j : ℕ) :
    (table step p j).length = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [table, extendTable, List.length_append, List.length_singleton, ih]


private theorem table_spec {step : StepData → C} (hs : StepSpec step) (p : ℕ × ℕ)
    (j : ℕ) (hj : j ≤ p.1) :
    ∀ i, i ≤ j → ‖cval ((table step p j).getD i z) - value i‖ ≤ eps (precision p i) := by
  induction j with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simpa [table, z] using (eps_pos (precision p 0)).le
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    intro i hi
    rw [table, extendTable]
    dsimp only
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [List.getD_append_right _ _ _ _ (table_length step p j).le,
        table_length, Nat.sub_self, List.getD_cons_zero, value.eq_2]
      have ha : j.unpair.2.unpair.1 ≤ j :=
        (Nat.unpair_left_le _).trans (Nat.unpair_right_le _)
      have hb : j.unpair.2.unpair.2 ≤ j :=
        (Nat.unpair_right_le _).trans (Nat.unpair_right_le _)
      have hu := cap_spec (ha.trans hj')
      have hv := cap_spec (hb.trans hj')
      have hchild (k : ℕ) (hk : k ≤ j) :
          ‖cval ((table step p j).getD k z) - value k‖ ≤
            eps (CircleApprox.refine (cap p.1) (precision p (j+1))) :=
        (ih hj' k hk).trans (eps_anti (precision_child p (Nat.lt_succ_of_le hk) hj))
      exact hs _ _ _ _ _ _ _ _ _ hu.1 hu.2.1 hv.2.1 hu.2.2 (hchild _ ha) (hchild _ hb)
    · rw [List.getD_append _ _ _ _ (by rw [table_length]; exact hlt)]
      exact ih hj' i (Nat.le_of_lt_succ hlt)

/-- One total primitive recursive numerical evaluator, uniform in both
the expression code and the requested inverse error. -/
theorem approximation : ∃ F : ℕ × ℕ → C, Primrec F ∧
    ∀ s n, ‖cval (F (s,n)) - value s‖ ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨step,h,hs⟩ := step_approximation
  refine ⟨fun p => (table step p p.1).getD p.1 z,
    (Primrec.list_getD z).comp ((table_pr h).comp Primrec.id Primrec.fst) Primrec.fst, ?_⟩
  intro s n
  have ht := table_spec hs (s,n) s le_rfl s le_rfl
  simpa only [precision, Nat.sub_self, schedule, eps] using ht

#print axioms approximation


private theorem nonneg_rval_pr : PrimrecPred (fun r : R => 0 ≤ rval r) := by
  apply (Primrec.nat_le.comp
    (show Primrec (fun r : R => r.2.1) from Primrec.fst.comp Primrec.snd)
      Primrec.fst).of_eq
  intro r
  rw [rval, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
  exact Nat.cast_le.symm

private theorem sign_guard {H : ℕ} {r q : ℝ}
    (hsep : r ≠ 0 → 1 ≤ (H : ℝ) * |r|) (he : |q-r| ≤ eps (2*H)) :
    0 ≤ q + eps (2*H) ↔ 0 ≤ r := by
  rw [abs_le] at he
  constructor
  · intro h
    by_contra! hr
    have hs := hsep hr.ne
    rw [abs_of_neg hr] at hs
    have hsmall : (H : ℝ) * (2 * eps (2*H)) < 1 := by
      rw [eps, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      push_cast
      linarith
    exact (not_lt_of_ge hs) <| lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hsmall
  · intro hr
    linarith

private theorem coord_sign {f : C → R} {r : ℂ → ℝ} (hf : Primrec f)
    (hc : ∀ u x, |rval (f u) - r x| ≤ ‖cval u - x‖)
    (hr : ∀ x, r x = x.re ∨ r x = x.im) :
    PrimrecPred (fun s : ℕ => 0 ≤ r (value s)) := by
  obtain ⟨F,hF,he⟩ := approximation
  let m := fun s => 2 * mulSubHeight s 1 0
  have hm : Primrec m := Primrec.nat_mul.comp (Primrec.const 2)
    (mulSubHeight_primrec Primrec.id (Primrec.const 1) (Primrec.const 0))
  have hq : Primrec (fun s => f (F (s, m s))) := hf.comp (hF.comp (Primrec.id.pair hm))
  have hd : Primrec (fun s => ((1, 0, m s) : R)) :=
    (Primrec.const 1).pair ((Primrec.const 0).pair hm)
  apply (nonneg_rval_pr.comp (pr_radd.comp hq hd)).of_eq
  intro s
  have hd' : rval (1, 0, m s) = eps (m s) := by simp [rval, eps]
  rw [rval_radd, hd']
  have hsep : r (value s) ≠ 0 → 1 ≤ (mulSubHeight s 1 0 : ℝ) * |r (value s)| := by
    simpa only [Nat.cast_one, one_mul, Int.cast_zero, sub_zero] using
      (mulSubHeight_coord s 1 0 0 le_rfl (hr (value s))).2.2
  exact sign_guard hsep ((hc (F (s, m s)) (value s)).trans (he s (m s)))

/-- Exact comparison against zero. In particular, a negative approximation
to a zero real part is handled by testing the upper error endpoint. -/
theorem real_sign : PrimrecPred (fun s : ℕ => 0 ≤ (value s).re) :=
  coord_sign (f := Prod.fst) (r := Complex.re) Primrec.fst
    (fun u x => Complex.abs_re_le_norm (cval u - x)) (fun _ => .inl rfl)

theorem imag_sign : PrimrecPred (fun s : ℕ => 0 ≤ (value s).im) :=
  coord_sign (f := Prod.snd) (r := Complex.im) Primrec.snd
    (fun u x => Complex.abs_im_le_norm (cval u - x)) (fun _ => .inr rfl)

#print axioms real_sign
#print axioms imag_sign

end QuantumCapacity.ScalarCode

