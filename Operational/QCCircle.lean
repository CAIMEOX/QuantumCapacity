import QCCircleArithmetic
import QCCircleBounds

/-! The finite polynomials used in the analytic estimate have exact
primitive recursive Gaussian rational codes. -/

namespace QuantumCapacity.CircleApprox

variable {α β : Type} [Primcodable α] [Primcodable β]

def Exact (z : α → ℂ) : Prop :=
  ∃ F : α → C, Primrec F ∧ ∀ a, cval (F a) = z a

namespace Exact
open Primrec

variable {z w : α → ℂ} {m n : α → ℕ}

theorem congr (hz : Exact z) (e : ∀ a, z a = w a) : Exact w := funext e ▸ hz

theorem pull (hz : Exact z) {g : β → α} (hg : Primrec g) : Exact fun b => z (g b) := by
  obtain ⟨F,hr,he⟩ := hz
  exact ⟨_,hr.comp hg,fun _ => he _⟩

theorem const (c : C) : Exact (fun _ : α => cval c) := ⟨_, Primrec.const c, fun _ => rfl⟩

theorem i : Exact (fun _ : α => Complex.I) := by
  refine (const ((0,0,0),1,0,0)).congr ?_
  intro _
  apply Complex.ext <;> simp [cval, rval]

theorem neg_one : Exact (fun _ : α => -1) := by
  refine (const ((0,1,0),0,0,0)).congr ?_
  intro _
  apply Complex.ext <;> simp [cval, rval]

theorem div_succ (hm : Primrec m) (hn : Primrec n) :
    Exact fun a => (m a : ℂ) / ((n a : ℂ) + 1) := by
  refine ⟨_, (hm.pair ((Primrec.const 0).pair hn)).pair (Primrec.const (0,0,0)), ?_⟩
  intro a
  change cval ((m a, 0, n a),0,0,0) = (m a : ℂ) / ((n a : ℂ) + 1)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast (n a),
      ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div]
  apply Complex.ext <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;> simp [cval, rval]

theorem mul (hz : Exact z) (hw : Exact w) : Exact fun a => z a * w a := by
  obtain ⟨F,hF,eF⟩ := hz
  obtain ⟨G,hG,eG⟩ := hw
  exact ⟨_, pr_cmul.comp hF hG, fun a => by rw [cval_cmul, eF, eG]⟩

theorem pow (hz : Exact z) (hn : Primrec n) : Exact fun a => z a ^ n a := by
  obtain ⟨F,hF,eF⟩ := hz
  have hstep : Primrec₂ (fun a (r : ℕ × C) => cmul r.2 (F a)) :=
    Primrec₂.mk (pr_cmul.comp (snd.comp snd) (hF.comp fst))
  refine ⟨_, (Primrec.nat_rec (Primrec.const ((1,0,0),0,0,0)) hstep).comp .id hn, ?_⟩
  intro a
  dsimp only [id_eq]
  induction n a with
  | zero => apply Complex.ext <;> simp [cval, rval]
  | succ j ih =>
    simp only [cval_cmul, pow_succ, eF, ih]

theorem sum {u : α × ℕ → ℂ} (hu : Exact u) (hn : Primrec n) :
    Exact fun a => ∑ j ∈ Finset.range (n a), u (a,j) := by
  obtain ⟨F,hF,eF⟩ := hu
  have hstep : Primrec₂ (fun a (r : ℕ × C) => cadd r.2 (F (a, r.1))) :=
    Primrec₂.mk (pr_cadd.comp (snd.comp snd) (hF.comp (fst.pair (fst.comp snd))))
  refine ⟨_, (Primrec.nat_rec (Primrec.const ((0,0,0),0,0,0)) hstep).comp .id hn, ?_⟩
  intro a
  dsimp only [id_eq]
  induction n a with
  | zero => apply Complex.ext <;> simp [cval, rval]
  | succ j ih =>
    simp only [cval_cadd, Finset.sum_range_succ, eF, ih]

private theorem pr_factorial : Primrec Nat.factorial := by
  have h : Primrec₂ (fun n k : ℕ => (n+1)*k) :=
    Primrec₂.mk (nat_mul.comp (succ.comp fst) snd)
  refine (Primrec.nat_rec₁ 1 h).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ j ih => simp only [ih, Nat.factorial_succ]

private theorem inv_factorial (hn : Primrec n) : Exact fun a => ((n a).factorial : ℂ)⁻¹ := by
  refine (div_succ (Primrec.const 1) (pred.comp (pr_factorial.comp hn))).congr ?_
  intro a
  rw [← Nat.cast_succ, Nat.succ_pred_eq_of_pos (Nat.factorial_pos _), Nat.cast_one, one_div]

theorem of_quarter (hn : Primrec n) : Exact fun a => (quarter (n a) : ℂ) := by
  have h : Exact (fun p : α × ℕ => (-1:ℂ) ^ p.2 * (↑(1:ℕ) / (↑(2*p.2 : ℕ) + 1))) :=
    (neg_one.pow snd).mul (div_succ (Primrec.const 1) (nat_mul.comp (Primrec.const 2) snd))
  refine (h.sum (nat_mul.comp (Primrec.const 2) hn)).congr ?_
  intro a
  simp [quarter, div_eq_mul_inv]

theorem of_ratio (hm : Primrec m) (hn : Primrec n) :
    Exact fun a => (ratio (m a) (n a) : ℂ) := by
  refine (div_succ (nat_mod.comp hn (succ.comp hm)) hm).congr ?_
  intro a
  simp [ratio]

theorem of_polynomial (hz : Exact z) (hn : Primrec n) :
    Exact fun a => polynomial (z a) (n a) := by
  have h : Exact (fun p : α × ℕ => z p.1 ^ p.2 * (p.2.factorial : ℂ)⁻¹) :=
    ((hz.pull fst).pow snd).mul (inv_factorial snd)
  refine (h.sum hn).congr ?_
  intro a
  simp only [polynomial, div_eq_mul_inv]

end Exact

theorem root_approximation :
    ∃ F : (ℕ × ℕ) × ℕ → C, Primrec F ∧ ∀ d k n,
      ‖cval (F ((d,k),n)) - ScalarCode.rootOfUnity d k‖ ≤ 1 / ((n:ℝ) + 1) := by
  have hm : Primrec (fun p : (ℕ × ℕ) × ℕ => count p.2) :=
    Primrec.nat_mul.comp (Primrec.const 81) (Primrec.succ.comp Primrec.snd)
  have hz : Exact (fun p : (ℕ × ℕ) × ℕ => eighth p.1.1 p.1.2 (count p.2)) := by
    have hr : Exact (fun p : (ℕ × ℕ) × ℕ => (ratio p.1.1 p.1.2 : ℂ)) :=
      Exact.of_ratio (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    simp only [eighth, Complex.ofReal_mul]
    exact (Exact.i.mul (hr.mul (Exact.of_quarter hm))).of_polynomial hm
  obtain ⟨F,hF,eF⟩ := hz.pow (Primrec.const 8)
  refine ⟨F, hF, fun d k n => ?_⟩
  rw [eF]
  exact estimate d k n

#print axioms root_approximation
end QuantumCapacity.CircleApprox
