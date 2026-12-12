import QGapSmallPack

/-!
# The two numerical margins in (35)

The hypotheses keep the entropy estimates distinct. The lower bound
uses (13), a lower bound for the linear adjustment and the lower estimate
(40) on a specified input. The upper bound uses the reverse adjustment
and (39) on the arbitrary input under consideration. No equality of
optimal distributions on the two sides is assumed.
-/

open Real
namespace QGap.Small.Plan
variable (a : Plan)

/-- Hk+a, before the two known integral offsets. -/
def baseline (H : ℕ) := H*a.k + a.hash H
def offset (H b b' : ℕ) := a.baseline H + b + b'
def low (H b b' : ℕ) : ℚ := a.offset H b b' - 3*a.rationalGap H/4
def high (H b b' : ℕ) : ℚ := a.offset H b b' - a.rationalGap H/3
def decideHigh (H b b' : ℕ) (r : ℚ) : Bool :=
  decide ((a.low H b b' + a.high H b b')/2 < r)

theorem yes_score {H n : ℕ} (hH : a.packing ≤ H) {S : ℝ}
    (h13 : n*(a.baseline H:ℝ) - n*a.winter H -
      2*a.τ*a.h*(γ a.x)^2*QGapSignals.remainder a.t a.u*((n:ℝ)*H*a.d) ≤ S) :
    n*((a.baseline H:ℝ) - a.gap H/8) ≤ S := by
  have ht := a.τ_bounds.1
  have hh := a.h_bounds.1
  have he := a.pair.2.2.2.2.2.1
  have h₁ := mul_le_mul_of_nonneg_left he.le
    (show 0 ≤ 2*a.τ*a.h*(γ a.x)^2*((n:ℝ)*H*a.d) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (a.winter_small hH).2.le (Nat.cast_nonneg n)
  unfold gap price B at h₂ ⊢
  linarith only [h13,h₁,h₂]

/-- The coding lower bound needs only one block and one input. -/
theorem yes_side {H n b b' : ℕ} (hH : a.packing ≤ H) (hn : 0 < n)
    {S f I Q : ℝ}
    (h13 : n*(a.baseline H:ℝ) - n*a.winter H -
      2*a.τ*a.h*(γ a.x)^2*QGapSignals.remainder a.t a.u*((n:ℝ)*H*a.d) ≤ S)
    (hlin : S+n*((b:ℝ)-a.gap H/16) ≤ f)
    (h40 : f+n*((b':ℝ)-a.gap H/16) ≤ I)
    (hq : I/n ≤ Q) :
    (a.offset H b b':ℝ) - a.gap H/4 ≤ Q := by
  apply le_trans _ hq
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),offset]
  push_cast
  linarith only [a.yes_score hH h13,hlin,h40]

/-- The upper estimate holds separately at each positive block length. -/
theorem no_side {H n b b' : ℕ} (hn : 0 < n) {S f I : ℝ}
    (hscore : S < n*((a.baseline H:ℝ)-a.gap H))
    (hlin : f ≤ S+n*((b:ℝ)+a.gap H/16))
    (h39 : I ≤ f+n*((b':ℝ)+a.gap H/16)) :
    I/n ≤ (a.offset H b b':ℝ) - 7*a.gap H/8 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn),offset]
  push_cast
  linarith only [hscore,hlin,h39]

/-- The supremum need not be achieved. The witness providing the classical
upper bound can depend on the arbitrary quantum input and block length. -/
theorem no_sup {H b b' : ℕ} {T : Type*} (n : T → ℕ) (I : T → ℝ)
    (hn : ∀ t, 0 < n t)
    (hall : ∀ t, ∃ S f : ℝ, S < n t*((a.baseline H:ℝ)-a.gap H) ∧
      f ≤ S+n t*((b:ℝ)+a.gap H/16) ∧ I t ≤ f+n t*((b':ℝ)+a.gap H/16))
    {Q : ℝ} (hq : IsLUB (Set.range (fun t => I t / n t)) Q) :
    Q ≤ (a.offset H b b':ℝ) - 7*a.gap H/8 := by
  apply hq.2
  rintro _ ⟨t,rfl⟩
  obtain ⟨_,_,hs,hl,h39⟩ := hall t
  exact a.no_side (hn t) hs hl h39

theorem thresholds {H : ℕ} (hH : a.packing ≤ H) (b b' : ℕ) :
    (a.offset H b b':ℝ) - 7*a.gap H/8 < a.low H b b' ∧
    (a.high H b b':ℝ) < (a.offset H b b':ℝ) - a.gap H/4 ∧
    8 < (a.high H b b':ℝ) - a.low H b b' := by
  rw [low,high]
  push_cast
  obtain ⟨hl,hu⟩ := a.gap_bounds H
  have hp := (a.packed hH).1
  constructor
  · linarith only [hp,hl]
  exact ⟨by linarith only [hp,hu],by linarith only [hp]⟩

/-- A rational comparison for an approximation with absolute error one.
The same margin accommodates an additional perturbation of up to one. -/
theorem decide_correct {H : ℕ} (hH : a.packing ≤ H) (b b' : ℕ) {Q : ℝ} {r : ℚ}
    (hr : |(r:ℝ)-Q| ≤ 2) :
    ((a.offset H b b':ℝ) - a.gap H/4 ≤ Q → a.decideHigh H b b' r = true) ∧
    (Q ≤ (a.offset H b b':ℝ) - 7*a.gap H/8 → a.decideHigh H b b' r = false) := by
  obtain ⟨hl,hu,hgap⟩ := a.thresholds hH b b'
  obtain ⟨h₁,h₂⟩ := abs_le.mp hr
  unfold decideHigh
  constructor
  · intro h
    apply decide_eq_true
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    linarith only [h₁,h,hu,hgap]
  · intro h
    apply decide_eq_false
    rw [not_lt,← Rat.cast_le (K := ℝ)]
    push_cast
    linarith only [h₂,h,hl,hgap]

#print axioms yes_side
#print axioms no_sup
#print axioms decide_correct

end QGap.Small.Plan
