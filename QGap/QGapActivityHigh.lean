import QGapActivity
import QGapFlagBridgeScore

/-!
# Q4–Q7. Passing the physical entropy score to the common experiment

The two quantities in (5) are evaluated at the actual mask rates. The
decomposition is exact after conditioning on the classical flags and
masks. Hextra is the additional conditional entropy on Bob's side.
-/

open Finset QGapMasks QGapSignals QGapNoise
open QGap.Resampling (Flags)
noncomputable section
namespace QGap.FlagBridge.Experiment.Probe

variable {ι Ω A : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω]
  {e : Experiment ι Ω} (q : Probe e)

def entropyGap (f : Flags ι) (J : Finset ι) :=
  q.Hsub f ∅ univ - ev univ (q.activation f) (fun a => q.Hsub f a J)

def correction (f : Flags ι) (J : Finset ι) :=
  ((Fintype.card ι:ℝ) - J.card) * bitH q.u - e.τ * bitH q.t * ∑ i, q.factorX f i

lemma Df_eq (f : Flags ι) (J : Finset ι) :
    q.Df f J =
      bitH q.t * (∑ i, q.activation f i) + J.card * bitH q.u -
        ev univ (q.activation f) (fun a => q.Hsub f a J) := by
  have h (F G : Finset ι → ℝ) :
      ev univ (q.activation f) (fun a => F a - G a) =
      ev univ (q.activation f) F - ev univ (q.activation f) G := by
    simp only [ev,mul_sub,sum_sub_distrib]
  unfold Df deficit
  simp_rw [mul_comm (_:ℝ) (bitH q.t)]
  rw [h,Masks.ev_add,ev_const,Masks.ev_scale,Masks.ev_card]

lemma gap_fixed (f : Flags ι) (J : Finset ι) :
    q.entropyGap f J = q.correction f J + e.τ * bitH q.t * q.L f J := by
  rw [L,mul_div_cancel₀ _ (mul_pos q.hτ q.bit_pos).ne',Df_eq,DY,deficit,
    entropyGap,correction,card_empty,card_univ]
  simp only [activation,← mul_sum,Nat.cast_zero]
  ring

variable [Nonempty ι]

def averageGap := QGapMasks.signal univ e.W.p q.entropyGap rateOf
def averageCorrection := QGapMasks.signal univ e.W.p q.correction rateOf

/-- Equation (5). The terms involving masks are averaged given f.
No independence between their rates and f is imposed. -/
theorem gap_eq :
    q.averageGap = q.averageCorrection + e.τ * bitH q.t * e.totalSignal q.F := by
  have hn : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hi (f : Flags ι) (J : Finset ι) :
      q.entropyGap f J = q.correction f J +
        (e.τ * bitH q.t * Fintype.card ι) * q.F f J := by
    rw [F,mul_assoc (e.τ * bitH q.t),mul_div_cancel₀ _ hn.ne']
    exact q.gap_fixed f J
  rw [averageGap,averageCorrection,totalSignal,← mul_assoc]
  change e.W.E (fun f => ev univ (rateOf f) (q.entropyGap f)) =
    e.W.E (fun f => ev univ (rateOf f) (q.correction f)) +
      (e.τ * bitH q.t * Fintype.card ι) * e.W.E (fun f => ev univ (rateOf f) (q.F f))
  rw [← e.W.E_mul,← e.W.E_add]
  refine e.W.E_congr fun f _ => ?_
  rw [← Masks.ev_scale,← Masks.ev_add]
  exact Flagged.ev_congr (hi f)

/-- Equation (6) formed from the actual mixture entropies and prices. -/
def adjusted (Hextra : ℝ) :=
  Hextra + q.averageGap - q.averageCorrection -
    e.τ * bitH q.t * e.γ^2 * (e.totalRate + q.β*e.totalCost)

lemma adjusted_eq (Hextra : ℝ) :
    q.adjusted Hextra = e.score q.F (bitH q.t) q.β Hextra := by
  rw [adjusted,gap_eq,score]
  ring

/-- Construct the input to Q7 using (14) on the physical expression.
The three entropy caps are kept explicit. No prediction or
supermodularity hypothesis on the score is needed. -/
theorem high [Fintype A] [DecidableEq A] (Y : Ω → A)
    {mk hash δ θ Hextra : ℝ}
    (hrho : 3*e.ρ ≤ 1/2) (hg : 0 < e.γ) (hsmall : e.γ^2 ≤ 1/12)
    (hδ : δ ≤ 6*(e.γ^2)^3) (hb : 0 < q.β) (hb' : q.β ≤ e.γ^2) (hθ : θ ≤ 1)
    (hhash : (1-δ + 2*e.τ*bitH q.t + 2*e.τ)*Fintype.card ι ≤ hash)
    (cap : Hextra ≤ mk + hash) (capX : Hextra ≤ mk + e.entropyF e.X)
    (capK : Hextra ≤ e.entropyF Y + hash)
    (h14 : mk + hash - θ*(e.τ*bitH q.t)*(q.β*e.γ^2)*Fintype.card ι ≤ q.adjusted Hextra) :
    e.High Y q.F mk hash (bitH q.t) δ q.β θ Hextra := by
  rw [q.adjusted_eq] at h14
  exact ⟨hrho,hg,hsmall,q.hτ,q.bit_pos,hδ,hb,hb',hθ,hhash,cap,capX,capK,q.supermod,q.h9,h14⟩

#print axioms gap_eq
#print axioms high

end QGap.FlagBridge.Experiment.Probe
