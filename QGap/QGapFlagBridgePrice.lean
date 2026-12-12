import QGapFlagBridgePhysical

/-!
# The correction is an input-linear fee

Evaluate both public flags under their actual input-conditioned law.
The uncorrected block entropy difference plus the expected sum of these
local fees is exactly the score in the strict upper bound.
-/
open Finset Real QGapSignals QGapNoise QGap.Readback.Tags
open QGap.Resampling (Flags E E_congr E_mul E_sum E_add E_const E_sub refresh)
noncomputable section
namespace QGap.FlagBridge.Experiment

variable {ι Ω A : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω] (e : Experiment ι Ω)

lemma weight_mean (i : ι) :
    e.W.E (fun f => weightOf f i) = E e.P (fun w => meanFlag (e.u w i)) := by
  let R := refresh e.base (fun _ => ()) e.t false
  rw [← e.public_E, ← e.input_E (fun w => meanFlag (e.u w i)),jointLaw,R.stationary i]
  apply E_congr
  intro s
  simp only [R,refresh,weightOf,Function.update_self,QGap.Resampling.avg_flag]
  rfl

namespace Probe
variable {e} (q : Probe e)

def fee (u v : ℚ) :=
  -(1 - meanRate v) * bitH q.u + e.τ * bitH q.t * (1 + q.β * meanFlag u) -
    e.τ * bitH q.t * e.γ^2 * (meanRate v + q.β * price u v)

def charge (w : Ω) := ∑ i, q.fee (e.u w i) (e.v w i)

lemma factor_mean :
    e.W.E (fun f => ∑ i, q.factorX f i) =
      E e.P (fun w => ∑ i, (1 + q.β * meanFlag (e.u w i))) := by
  rw [e.W.E_sum univ q.factorX,
    E_sum e.P (fun i w => 1 + q.β * meanFlag (e.u w i))]
  refine sum_congr rfl fun i _ => ?_
  unfold factorX
  rw [e.W.E_add,e.W.E_const,e.W.E_mul,e.weight_mean,E_add,E_const,E_mul]

lemma correction_fixed (f : Flags ι) :
    QGapMasks.ev univ (rateOf f) (q.correction f) =
    bitH q.u * (Fintype.card ι - ∑ i, rateOf f i) -
      e.τ * bitH q.t * ∑ i, q.factorX f i := by
  have sub (g h : Finset ι → ℝ) :
      QGapMasks.ev univ (rateOf f) (fun J => g J - h J) =
      QGapMasks.ev univ (rateOf f) g - QGapMasks.ev univ (rateOf f) h := by
    simp only [QGapMasks.ev,mul_sub,sum_sub_distrib]
  unfold correction
  simp_rw [mul_comm (_ - _) (bitH q.u)]
  rw [sub,QGapMasks.ev_const,Masks.ev_scale,sub,QGapMasks.ev_const,Masks.ev_card]

lemma correction_mean :
    q.averageCorrection = bitH q.u * (Fintype.card ι - e.totalRate) -
      e.τ * bitH q.t * E e.P (fun w => ∑ i, (1 + q.β * meanFlag (e.u w i))) := by
  change e.W.E (fun f => QGapMasks.ev univ (rateOf f) (q.correction f)) = _
  simp_rw [q.correction_fixed]
  rw [e.W.E_sub,e.W.E_mul,e.W.E_sub,e.W.E_const,e.rate_eq,e.W.E_mul,q.factor_mean]

lemma charge_fixed (w : Ω) :
    q.charge w = bitH q.u * ((∑ i, meanRate (e.v w i)) - Fintype.card ι) +
      e.τ * bitH q.t * (∑ i, (1 + q.β * meanFlag (e.u w i))) -
      e.τ * bitH q.t * e.γ^2 * ((∑ i, meanRate (e.v w i)) +
        q.β * ∑ i, price (e.u w i) (e.v w i)) := by
  have hn : ∑ _i : ι, (1:ℝ) = Fintype.card ι := by simp
  rw [← hn,← sum_sub_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold fee; ring

theorem charge_mean :
    E e.P q.charge = -q.averageCorrection -
      e.τ * bitH q.t * e.γ^2 * (e.totalRate + q.β*e.totalCost) := by
  rw [q.correction_mean,E_congr e.P q.charge_fixed,E_sub,E_add,E_mul,E_sub,E_const,
    E_mul,E_mul,E_add,E_mul]
  unfold totalRate totalCost
  ring

theorem score_eq [Fintype A] [DecidableEq A] (Y : Ω → A) :
    q.adjusted (q.increment Y) = q.bob Y - q.eve + E e.P q.charge := by
  rw [q.adjusted_physical,q.charge_mean]
  ring

end Probe
#print axioms Probe.charge_mean
#print axioms Probe.score_eq
end QGap.FlagBridge.Experiment

open QGap.Resampling QGap.Readback QGap.FlagBridge
namespace QGap.Small.Plan

variable (a : Plan) {V G I T J Z Ω : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype G] [Nonempty G] [LinearOrder (V × G)] [Fintype I] [Fintype T] [Fintype Ω]
  [Fintype Z] [DecidableEq Z]
  {H n : ℕ} (hH : a.packing ≤ H)
  (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : QGap.Resampling.Law T)
  (hdim : Fintype.card G = a.d) (hcount : Fintype.card I = a.L)
  (hw : totalLength W = a.W) (hv : Fintype.card V = n*H)
  (e : Experiment (V × G) Ω)
  (hg : e.γ = γ a.x) (hr : e.ρ = ρ a.x) (hτ : e.τ = a.τ)
  (M : Activity.MatrixEntropy ((V × G) ⊕ (V × G)))
  (labels : Ω → Word G → V → (Fin a.k → Bool) × J)
  (hd : ∀ w, 0 < e.P.mass w → Decodes W (labels w) (e.u w) (e.v w))
  (hp : ∀ w, 0 < e.P.mass w → ∀ t, 0 < μ.mass t → ∀ v, test t (reported W (labels w) v))
  (hs : ∀ w i j, e.u w i ≠ e.v w j → (a.Δ:ℝ) ≤ |(e.u w i : ℝ) - (e.v w j : ℝ)|)
  (map : ((V × G) → Bool) → Z) (hlen : Fintype.card Z ≤ 2^(n*a.hash H))


include hH hdim hcount hw hv hg hr hd hp hs hlen

/-- A directly input-linear version of the low-side score bound. -/
theorem strict_fee (hno : ∀ p : Action V G, (a.g:ℝ) ≤ Readback.rejection W test μ p) :
    let q := a.probe e hτ M.principles
    q.bob (fun w => (roots (labels w),map (e.X w))) - q.eve + E e.P q.charge <
        n*((a.baseline H:ℝ)-a.gap H) := by
  dsimp only
  rw [← Experiment.Probe.score_eq]
  exact a.strict_expanded hH W test μ hdim hcount hw hv e hg hr hτ M labels hd hp hs map hlen hno

/-- The two remaining estimates are the finite physical implementation
of the linear fee and the all-input quantum compiler bound (39). -/
theorem no_case_fee {b b' : ℕ} {Ic f : ℝ} (hn : 0 < n)
    (hno : ∀ p : Action V G, (a.g:ℝ) ≤ Readback.rejection W test μ p)
    (hlin :
      let q := a.probe e hτ M.principles
      f ≤ q.bob (fun w => (roots (labels w),map (e.X w))) - q.eve + E e.P q.charge +
        n*((b:ℝ)+a.gap H/16))
    (h39 : Ic ≤ f+n*((b':ℝ)+a.gap H/16)) :
    Ic/n ≤ (a.offset H b b':ℝ) - 7*a.gap H/8 :=
  a.no_side hn (a.strict_fee hH W test μ hdim hcount hw hv e hg hr hτ M labels hd hp hs
    map hlen hno) hlin h39

#print axioms strict_fee
#print axioms no_case_fee
end QGap.Small.Plan
