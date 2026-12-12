import QGapFlagBridgeScore

/-!
# From (14) and elementary entropy caps to (15)

There is no assumption on the symbols or on a hidden joint law of tags.
The average flag rate is computed by resampling one flag under the
explicit input-conditioned product, before choosing any matching.
-/
open Finset Real QGap.Resampling QGap.Readback QGap.Readback.Tags
open scoped Classical
noncomputable section
namespace QGap.FlagBridge.Experiment

variable {ι Ω A : Type} [Fintype Ω] [LinearOrder ι] [Fintype ι] (e : Experiment ι Ω)

omit [LinearOrder ι] in
lemma rate_nn : 0 ≤ e.totalRate := by
  apply sum_nonneg
  intro w _
  refine mul_nonneg (e.P.nonneg _) (sum_nonneg fun i _ => ?_)
  unfold meanRate
  linarith [(flag_range (e.v_range w i)).1]

omit [LinearOrder ι] in
lemma cost_nn : 0 ≤ e.totalCost := by
  apply sum_nonneg
  intro w _
  refine mul_nonneg (e.P.nonneg _) (sum_nonneg fun i _ => ?_)
  have hu : (0:ℝ) ≤ e.u w i := by exact_mod_cast (e.u_range w i).1
  have hv : (0:ℝ) ≤ e.v w i := by exact_mod_cast (e.v_range w i).1
  unfold price c
  positivity

lemma public_E (g : Flags ι → ℝ) :
    E e.jointLaw (fun s => g s.2) = e.W.E g := by
  rw [e.disintegrate]
  apply e.W.E_congr
  intro f _
  change QGapMasks.joint univ e.ρ (fun _ _ => (e.D.branch f).P.E (fun _ => g f)) = g f
  rw [(e.D.branch f).P.E_const,QGapNoise.Flagged.mixed_fixed e.ρ_lo]

lemma rate_eq : e.W.E (fun f => ∑ i, rateOf f i) = e.totalRate := by
  let B := refresh e.base (fun _ => ()) e.t true
  have he (i : ι) :
      E e.jointLaw (fun s => rateOf s.2 i) =
        E e.jointLaw (fun s => meanRate (e.v s.1.1 i)) := by
    unfold jointLaw
    rw [B.stationary i]
    apply E_congr
    intro w
    simp only [B, refresh, rateOf, Function.update_self,avg_rate]
    rfl
  rw [← e.public_E, totalRate, ← e.input_E (fun w => ∑ i, meanRate (e.v w i)),
    E_sum e.jointLaw (fun i w => rateOf w.2 i), E_sum e.jointLaw (fun i w => meanRate (e.v w.1.1 i))]
  exact Fintype.sum_congr _ _ he

variable [Nonempty ι]

lemma frac_eq :
    (Fintype.card ι : ℝ) * QGapMasks.frac univ e.W.p rateOf = e.totalRate := by
  change _ * e.W.E (fun f => (∑ i, rateOf f i) / (univ : Finset ι).card) = _
  rw [← e.W.E_mul,card_univ]
  simp only [mul_div_cancel₀ _ (QGapFourth.Data.card_pos_real ι).ne',e.rate_eq]

/-- The trivial bound in (9), without using a deficit estimate. -/
lemma trivial_M : e.D.M univ e.draw.z ≤ 1 := by
  refine le_trans ?_ (e.D.W.E_const 1).le
  apply e.D.W.E_mono
  intro f _
  refine le_trans ?_ (QGapMasks.ev_const univ (e.draw.z f) 1).le
  apply QGapNoise.Masks.ev_le (e.draw.valid f)
  intro b _
  unfold QGapMasks.pred
  have hn := QGapFourth.Data.card_pos_real ι
  refine le_trans (b := ∑ _i : ι, (1:ℝ)/Fintype.card ι) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [QGapNoise.Model.H,card_univ]
    apply div_le_div_of_nonneg_right _ hn.le
    refine le_trans ?_ ((e.D.branch f).P.E_const 1).le
    apply QGapNoise.Law.E_mono
    intro w _
    rw [← one_pow 2, sq_le_sq, abs_one]
    exact abs_le.mpr ((e.D.branch f).P.bias_bound _ _)
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']

variable {e} [Fintype A] [DecidableEq A]
  {Y : Ω → A} {F : Flags ι → Finset ι → ℝ} {mk hash h δ β θ Hextra : ℝ}
  (H : e.High Y F mk hash h δ β θ Hextra)
include H

namespace High
lemma signal_cap : e.totalSignal F ≤ Fintype.card ι * (1+β : ℝ) := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hp := H.predict e.draw.z e.draw.valid
  exact (hp.trans (e.D.weighted_le H.hb.le weightOf weight_bounds e.draw.valid)).trans
    (mul_le_of_le_one_right (by linarith [H.hb]) e.trivial_M)

lemma deficit : mk + hash - 2*e.τ*h*Fintype.card ι ≤ Hextra := by
  have hcost := mul_nonneg (sq_nonneg e.γ)
    (add_nonneg e.rate_nn (mul_nonneg H.hb.le e.cost_nn))
  have h₀ := (sub_le_self (e.totalSignal F) hcost).trans H.signal_cap
  have hhigh := H.high
  rw [score] at hhigh
  have ht := mul_pos H.ht H.hh
  have hβ : θ*(β*e.γ^2) + (1+β) ≤ 2 := by
    have h₁ := mul_le_of_le_one_left (mul_nonneg H.hb.le (sq_nonneg e.γ)) H.hθ
    have h₂ := mul_le_of_le_one_right H.hb.le (by linarith only [H.hsmall] : e.γ^2 ≤ 1)
    linarith only [h₁,h₂,H.hb',H.hsmall]
  have h₁ := mul_le_mul_of_nonneg_left h₀ ht.le
  have h₂ := mul_le_mul_of_nonneg_left hβ (mul_nonneg ht.le (Nat.cast_nonneg (Fintype.card ι)))
  linarith only [hhigh,h₁,h₂]

lemma H_K : mk - 2*e.τ*h*Fintype.card ι ≤ e.entropyF Y := by
  linarith only [H.deficit,H.capK]

lemma H_X : (1-δ)*Fintype.card ι ≤ e.entropyF e.X - 2*e.τ*Fintype.card ι := by
  linarith only [H.deficit,H.capX,H.hhash]

lemma hδ_bound : e.D.δ univ ≤ δ := e.delta_bound H.H_X

lemma positive_error : 0 < e.uniformError δ β := by
  obtain ⟨f⟩ := e.W.exists_point
  have hc : 0 ≤ e.D.C := (e.D.common f) ▸ (e.D.branch f).C_nn
  have hδ := e.D.delta_nn H.hδ_bound
  have hr := e.ρ_lo
  exact lt_of_lt_of_le (by positivity : 0 < δ + 2*e.ρ + 2*e.ρ*e.D.C) (le_max_right ..)

lemma h15 :
    e.γ^2 * QGapMasks.frac univ e.W.p rateOf - β*e.γ^2 ≤
      QGapMasks.signal univ e.W.p F rateOf := by
  have hn := QGapFourth.Data.card_pos_real ι
  have hhigh := H.high
  rw [score] at hhigh
  have ht := mul_pos H.ht H.hh
  have hp := mul_nonneg (sq_nonneg e.γ) (mul_nonneg H.hb.le e.cost_nn)
  have hθ := mul_le_of_le_one_left (mul_nonneg
    (mul_nonneg ht.le (mul_nonneg H.hb.le (sq_nonneg e.γ))) hn.le) H.hθ
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sub,mul_left_comm (Fintype.card ι : ℝ) _ (QGapMasks.frac ..),e.frac_eq]
  apply le_of_mul_le_mul_left _ ht
  unfold totalSignal at hhigh
  linarith only [hhigh,H.cap,hθ,mul_nonneg ht.le hp]

end High

#print axioms High.h15
#print axioms High.H_K
#print axioms High.hδ_bound
end QGap.FlagBridge.Experiment
