import QGapFlagBridgeEntropy

/-!
# Quantitative hypotheses of the readback

The score in (6) uses total prices and total rates. The function F is
the set function in (4) divided by the number of edge coordinates.
The score increment is bounded against each classical record separately.
-/
open Finset Real QGap.Resampling QGap.Readback QGap.Readback.Tags
open scoped Classical
noncomputable section
namespace QGap.FlagBridge.Experiment

variable {ι Ω A : Type} [Fintype Ω] [LinearOrder ι] [Fintype ι] (e : Experiment ι Ω)

def δ₀ (δ : ℝ) := QGapNoise.Flagged.roundFee e.ρ e.γ (δ + 2*e.ρ*e.D.C)
def K := (1+e.ρ)/√e.γ
def rem (δ : ℝ) := QGapFourth.R₄ e.γ δ (e.δ₀ δ) e.K (QGapFourth.e₁ e.γ δ e.ρ)
def error (δ β : ℝ) := QGapFourth.η e.γ δ (e.δ₀ δ) e.K e.ρ β
def fourthError (δ β : ℝ) := QGapFourth.e₄ (QGapFourth.e₁ e.γ δ e.ρ) (e.error δ β)
def uniformError (δ β : ℝ) := max (e.error δ β) (δ + 2*e.ρ + 2*e.ρ*e.D.C)

def totalRate := E e.P (fun w => ∑ i, meanRate (e.v w i))
def totalCost := E e.P (fun w => ∑ i, price (e.u w i) (e.v w i))
def totalSignal (F : Flags ι → Finset ι → ℝ) :=
  (Fintype.card ι : ℝ) * QGapMasks.signal univ e.W.p F rateOf
def score (F : Flags ι → Finset ι → ℝ) (h β Hextra : ℝ) :=
  Hextra + e.τ*h*(e.totalSignal F - e.γ^2*(e.totalRate + β*e.totalCost))

/-- The local quantum inputs are supermodularity, the signal bound
(9), and elementary entropy caps. All other hypotheses describe
the parameters and the high-score event (14). -/
structure High [Fintype A] [DecidableEq A] (Y : Ω → A)
    (F : Flags ι → Finset ι → ℝ) (mk hash h δ β θ Hextra : ℝ) : Prop where
  hrho : 3*e.ρ ≤ 1/2
  hg : 0 < e.γ
  hsmall : e.γ^2 ≤ 1/12
  ht : 0 < e.τ
  hh : 0 < h
  hδ : δ ≤ 6*(e.γ^2)^3
  hb : 0 < β
  hb' : β ≤ e.γ^2
  hθ : θ ≤ 1
  hhash : (1-δ + 2*e.τ*h + 2*e.τ)*Fintype.card ι ≤ hash
  cap : Hextra ≤ mk + hash
  capX : Hextra ≤ mk + e.entropyF e.X
  capK : Hextra ≤ e.entropyF Y + hash
  supermod : ∀ f, QGapMasks.Supermod (F f)
  predict : ∀ z, (∀ f, QGapMasks.Valid (z f)) → QGapMasks.signal univ e.W.p F z ≤
    e.D.weighted univ (fun f i => 1 + β * weightOf f i) z
  high : mk + hash - θ*(e.τ*h)*(β*e.γ^2)*Fintype.card ι ≤ e.score F h β Hextra

end QGap.FlagBridge.Experiment

#print axioms QGap.FlagBridge.Experiment.score
#print axioms QGap.FlagBridge.Experiment.High
