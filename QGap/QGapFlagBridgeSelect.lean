import QGapFlagBridgeRule

/-!
# One rule, one reward, one entropy budget

Combine the quantitative transfer with adaptive resampling. The bound (28)
controls precisely the permutation recovered from the public readout.
-/
open Finset Real QGap.Resampling QGap.Readback QGap.Readback.Tags
noncomputable section
namespace QGap.FlagBridge.Experiment

section Select
variable {ι Ω A : Type} [Fintype Ω] [LinearOrder ι] [Fintype ι] [Nonempty ι]
  (e : Experiment ι Ω)

structure Selected (F : Flags ι → Finset ι → ℝ) (δ β : ℝ) (R : Rule ι Ω) : Prop where
  penalty : e.ruleError R ≤ e.error δ β
  predictor : e.totalSignal F ≤ e.γ^2 * e.W.E (fun f => ∑ i, rateOf f i) +
    β*e.γ^2 * e.D.reward e.draw R weightOf +
    Fintype.card ι * (e.rem δ + β*e.γ^2 * e.fourthError δ β)

lemma Selected.errors {F : Flags ι → Finset ι → ℝ} {δ β : ℝ} {R : Rule ι Ω}
    (sel : e.Selected F δ β R) :
    E e.jointLaw (fun s => mistakes (e.rule R (e.Z s)) (e.x s.1) (e.y s.1)) ≤
      e.uniformError δ β * Fintype.card ι :=
  e.from_penalty R (sel.penalty.trans (le_max_left ..))

variable {e} [Fintype A] [DecidableEq A]
  {Y : Ω → A} {F : Flags ι → Finset ι → ℝ} {mk hash h δ β θ Hextra : ℝ}
  (H : e.High Y F mk hash h δ β θ Hextra)
include H

lemma High.select : ∃ R, e.Selected F δ β R := by
  obtain ⟨R,_,_,_,h26,h28⟩ := e.D.rigidity e.draw H.hrho H.hg H.hsmall H.hδ_bound H.hδ
    ⟨H.hb.le,H.hb'⟩ weightOf weight_bounds rate_bounds F H.supermod H.predict H.h15
  exact ⟨R, h26, h28⟩

/-- The same rule achieves (26), (28) and (29). -/
theorem High.debiased [DecidableEq (Extra ι)] (hη : 3*e.uniformError δ β ≤ 1/2) :
    ∃ R, e.Selected F δ β R ∧
      |e.D.reward e.draw R weightOf -
        E e.jointLaw (fun s => ∑ i, meanFlag (e.u s.1.1 i) *
          meanRate (e.v s.1.1 ((e.rule R (e.Z s)).perm i)))| ≤
        e5 (e.uniformError δ β) * Fintype.card ι := by
  obtain ⟨R,hR⟩ := H.select
  exact ⟨R, hR, e.bias R H.H_X hR.penalty H.positive_error hη⟩

end Select

section Pricing
variable {Ω V G A : Type} [Fintype Ω] [Fintype V] [Fintype G] [LinearOrder (V × G)]
  [Nonempty V] [Nonempty G] (e : Experiment (V × G) Ω)

def Utag (b : Base (V × G) Ω) := e.u b.1
def Vtag (b : Base (V × G) Ω) := e.v b.1

omit [Nonempty V] [Nonempty G] in
lemma totalRate_eq :
    rateTotal e.jointLaw (liftTags e.Vtag) = e.totalRate :=
  e.input_E (fun w => ∑ i, meanRate (e.v w i))

omit [Nonempty V] [Nonempty G] in
lemma totalCost_eq :
    cost e.jointLaw (liftTags e.Utag) (liftTags e.Vtag) = e.totalCost :=
  e.input_E (fun w => ∑ i, price (e.u w i) (e.v w i))

omit [Nonempty V] [Nonempty G] in
lemma public_rate_eq :
    E e.jointLaw (fun s => ∑ i, Rrate s i) = e.W.E (fun f => ∑ i, rateOf f i) :=
  e.public_E (fun f => ∑ i, rateOf f i)

lemma public_reward_eq (R : Rule (V × G) Ω) :
    reward e.jointLaw (matching e.extra (e.rule R)) Aflag Rrate =
      e.D.reward e.draw R weightOf := e.rate_reward R

variable {e} [Fintype A] [DecidableEq A]
  {Y : Ω → A} {F : Flags (V × G) → Finset (V × G) → ℝ}
  {mk hash h δ β θ Hextra : ℝ} (H : e.High Y F mk hash h δ β θ Hextra)
include H

lemma High.inputs {R : Rule (V × G) Ω} (sel : e.Selected F δ β R) :
    Inputs e.jointLaw (matching e.extra (e.rule R)) (liftTags e.Utag) (liftTags e.Vtag)
      Aflag Rrate (mk+hash) Hextra (e.τ*h) θ (e.γ^2) β
        (e.totalSignal F) (e.rem δ) (e.fourthError δ β) := by
  unfold Inputs
  rw [e.totalRate_eq,e.totalCost_eq,e.public_rate_eq,e.public_reward_eq]
  exact ⟨mul_pos H.ht H.hh,mul_pos H.hb (sq_pos_of_pos H.hg),H.cap,H.high,sel.predictor⟩

end Pricing

#print axioms High.select
#print axioms High.debiased
#print axioms High.inputs
end QGap.FlagBridge.Experiment
