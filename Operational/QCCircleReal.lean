import QCCircleStepBase

/-! Integer arithmetic for reciprocal and square root. Reciprocal is
only evaluated when the norm test certifies a positive denominator. -/
namespace QuantumCapacity.CircleApprox

def rnat (a : ℕ) : R := (a,0,0)
def creal (r : R) : C := (r,rnat 0)
def cneg (u : C) : C := (rneg u.1, rneg u.2)
def cstar (u : C) : C := (u.1, rneg u.2)

@[simp] theorem rval_rnat (a : ℕ) : rval (rnat a) = (a : ℝ) := by simp [rval,rnat]

@[simp] theorem cval_creal (r : R) : cval (creal r) = ↑(rval r) := by
  apply Complex.ext <;> simp [creal,cval]

@[simp] theorem cval_cneg (u : C) : cval (cneg u) = -cval u := by
  apply Complex.ext <;> simp [cneg,cval]

@[simp] theorem cval_cstar (u : C) : cval (cstar u) = star (cval u) := by
  apply Complex.ext <;> simp [cstar,cval]

def sqnorm (u : C) : R := radd (rmul u.1 u.1) (rmul u.2 u.2)

theorem rval_sqnorm (u : C) : rval (sqnorm u) = ‖cval u‖ ^ 2 := by
  simp [sqnorm, Complex.sq_norm, Complex.normSq_apply, cval]

def small (H : ℕ) (r : R) : Bool :=
  decide ((2*H)^2 * r.1 ≤ (r.2.2+1) + (2*H)^2 * r.2.1)

theorem small_iff (H : ℕ) (u : C) :
    small H (sqnorm u) = true ↔ 2 * (H:ℝ) * ‖cval u‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (by positivity : 0 ≤ 2 * (H:ℝ) * ‖cval u‖),
      mul_pow, ← rval_sqnorm, small, decide_eq_true_iff, rval, ← mul_div_assoc,
      div_le_iff₀ (by positivity), one_mul, mul_sub, sub_le_iff_le_add]
  norm_cast

def recipPos (r : R) : R := (r.2.2 + 1, 0, (r.1 - r.2.1).pred)

theorem rval_recipPos {r : R} (hr : 0 < rval r) : rval (recipPos r) = (rval r)⁻¹ := by
  unfold rval at hr
  rw [lt_div_iff₀ (by positivity), zero_mul, sub_pos] at hr
  have hp : r.2.1 < r.1 := by exact_mod_cast hr
  simp only [rval,recipPos,Nat.cast_zero, sub_zero, inv_div]
  rw [← Nat.cast_succ, Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hp), Nat.cast_sub hp.le,
    Nat.cast_add_one]

def guardedInv (H : ℕ) (u : C) : C :=
  bif small H (sqnorm u) then creal (rnat 0)
  else cmul (cstar u) (creal (recipPos (sqnorm u)))

theorem cval_guardedInv_zero {H : ℕ} {u : C} (hs : 2 * (H:ℝ) * ‖cval u‖ ≤ 1) :
    cval (guardedInv H u) = 0 := by
  simp [guardedInv, (small_iff H u).mpr hs]

theorem cval_guardedInv_pos {H : ℕ} {u : C} (hs : 1 < 2 * (H:ℝ) * ‖cval u‖) :
    cval (guardedInv H u) = (cval u)⁻¹ := by
  have ht : small H (sqnorm u) = false := by
    rw [Bool.eq_false_iff,Ne,small_iff]
    exact not_le_of_gt hs
  have hu : 0 < ‖cval u‖ := by
    by_contra! h
    have h' := le_antisymm h (norm_nonneg _)
    norm_num [h'] at hs
  have hp : 0 < rval (sqnorm u) := by rw [rval_sqnorm]; positivity
  rw [guardedInv,ht,Bool.cond_false,cval_cmul,cval_cstar,cval_creal,
    rval_recipPos hp,rval_sqnorm,Complex.sq_norm, Complex.inv_def]
  rfl

/-- The integer square root of a floored, scaled radicand gives a
lower approximation within one grid interval. -/
def radicand (r : R) (m : ℕ) : ℕ :=
  (r.1 - r.2.1) * (m + 1)^2 / (r.2.2 + 1)

def grid (r : R) (m : ℕ) : R := ((radicand r m).sqrt,0,m)

theorem grid_bound (r : R) (m : ℕ) :
    |rval (grid r m) - Real.sqrt (rval r)| ≤ 1 / ((m:ℝ)+1) := by
  by_cases hr : r.2.1 ≤ r.1
  · let a := radicand r m
    let b := a.sqrt
    have hL : b^2 * (r.2.2+1) ≤ (r.1 - r.2.1) * (m + 1)^2 := by
      rw [← Nat.le_div_iff_mul_le (Nat.succ_pos _), sq]
      exact Nat.sqrt_le a
    have hU : (r.1 - r.2.1) * (m + 1)^2 < (b+1)^2 * (r.2.2+1) := by
      rw [← Nat.div_lt_iff_lt_mul (Nat.succ_pos _), sq (b+1)]
      exact Nat.lt_succ_sqrt a
    have hL' : (b:ℝ)^2 * ((r.2.2:ℝ)+1) ≤
        ((r.1:ℝ) - r.2.1) * ((m:ℝ) + 1)^2 := by
      rw [← Nat.cast_sub hr]
      exact_mod_cast hL
    have hU' : ((r.1:ℝ) - r.2.1) * ((m:ℝ) + 1)^2 ≤
        ((b:ℝ)+1)^2 * ((r.2.2:ℝ)+1) := by
      rw [← Nat.cast_sub hr]
      exact_mod_cast hU.le
    have hv : 0 ≤ rval r := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hr)) (by positivity)
    have hl : (b:ℝ) / ((m:ℝ)+1) ≤ Real.sqrt (rval r) := by
      rw [Real.le_sqrt (by positivity) hv, div_pow, rval,
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact hL'
    have hu : Real.sqrt (rval r) ≤ ((b:ℝ)+1) / ((m:ℝ)+1) := by
      rw [Real.sqrt_le_left (by positivity), div_pow, rval,
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact hU'
    have eg : rval (grid r m) = (b:ℝ) / ((m:ℝ)+1) := by
      simp only [rval,grid,Nat.cast_zero,sub_zero]; rfl
    rw [eg,abs_of_nonpos (sub_nonpos.mpr hl)]
    rw [add_div] at hu
    linarith
  · have hr' := le_of_not_ge hr
    have hv : rval r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by exact_mod_cast hr')) (by positivity)
    rw [Real.sqrt_eq_zero_of_nonpos hv]
    simp [rval,grid,radicand,Nat.sub_eq_zero_of_le hr']
    positivity

section
open Primrec

theorem pr_rnat : Primrec rnat := Primrec.id.pair (const (0,0))
theorem pr_creal : Primrec creal := Primrec.id.pair (const _)
theorem pr_cneg : Primrec cneg := (pr_rneg.comp fst).pair (pr_rneg.comp snd)
theorem pr_cstar : Primrec cstar := fst.pair (pr_rneg.comp snd)

theorem pr_sqnorm : Primrec sqnorm :=
  pr_radd.comp (pr_rmul.comp fst fst) (pr_rmul.comp snd snd)

theorem pr_small : Primrec₂ small := by
  have h : Primrec (fun p : ℕ × R => (2*p.1)^2) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (nat_mul.comp (const 2) fst) (const 2)
  exact Primrec₂.mk (nat_le.decide.comp (nat_mul.comp h (fst.comp snd))
    (nat_add.comp (succ.comp (snd.comp (snd.comp snd))) (nat_mul.comp h (fst.comp (snd.comp snd)))))

theorem pr_recipPos : Primrec recipPos :=
  (succ.comp (snd.comp snd)).pair
    ((const 0).pair (pred.comp (nat_sub.comp fst (fst.comp snd))))

theorem pr_guardedInv : Primrec₂ guardedInv :=
  Primrec₂.mk <| cond (pr_small.comp fst (pr_sqnorm.comp snd)) (const _)
    (pr_cmul.comp (pr_cstar.comp snd) (pr_creal.comp (pr_recipPos.comp (pr_sqnorm.comp snd))))

theorem pr_radicand : Primrec₂ radicand := by
  have h : Primrec (fun p : R × ℕ => (p.2+1)^2) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (succ.comp snd) (const 2)
  exact Primrec₂.mk (nat_div.comp (nat_mul.comp
    (nat_sub.comp (fst.comp fst) (fst.comp (snd.comp fst))) h) (succ.comp (snd.comp (snd.comp fst))))

theorem pr_grid : Primrec₂ grid :=
  Primrec₂.mk ((nat_sqrt.comp (pr_radicand.comp fst snd)).pair ((const 0).pair snd))
end
end QuantumCapacity.CircleApprox
