import QGapPerfectLaw
import QGapFlagBridgeBudget

/-!
# Q6. The expected weight of a surviving matched edge

The two coin flips remain conditionally independent for arbitrary input
laws. Their parameters may coincide or be correlated. The price identity
requires a fixed matching, and uses equality of the numerical tags.
-/
open Finset QGap.Resampling QGap.FlagBridge QGap.Readback.Tags
open QGap.FlagBridge.Experiment
noncomputable section
namespace QGap.Perfect
variable {ι Ω : Type} [Fintype ι] [LinearOrder ι] [Fintype Ω] (e : Experiment ι Ω)

lemma joint_weight_mean (i j : ι) :
    e.W.E (fun f => weightOf f i * rateOf f j) =
      E e.P (fun w => meanFlag (e.u w i) * meanRate (e.v w j)) := by
  let A := refresh e.base (fun _ => ()) e.t false
  let R := refresh e.base (fun _ => ()) e.t true
  rw [← e.public_E, ← e.input_E (fun w => meanFlag (e.u w i) * meanRate (e.v w j)),jointLaw]
  calc
    _ = E (sample e.base e.t) (fun w => meanFlag (e.u w.1.1 i) * rateOf w.2 j) := by
      rw [A.stationary i]
      apply E_congr
      intro s
      simp only [A,refresh,weightOf,rateOf,Function.update_self,
        Function.update_of_ne (show (true,j) ≠ (false,i) by simp),mix,flag,
        Bool.false_eq_true,ite_true,ite_false,one_mul,zero_mul,mul_zero,add_zero]
      rfl
    _ = _ := by
      rw [R.stationary j]
      apply E_congr
      intro s
      simp only [R,refresh,rateOf,Function.update_self,mix,rate,
        Bool.false_eq_true,ite_true,ite_false,meanRate]
      change meanFlag (e.v s.1.1 j) * (meanFlag (e.u s.1.1 i) * (2/3)) +
        (1 - meanFlag (e.v s.1.1 j)) * (meanFlag (e.u s.1.1 i) * (1/3)) = _
      ring

lemma matched_cost (p : Equiv.Perm ι) (hm : ∀ w i, e.v w (p i) = e.u w i) :
    e.W.E (fun f => ∑ i, weightOf f i * rateOf f (p i)) = e.totalCost := by
  rw [e.W.E_sum univ (fun f i => weightOf f i * rateOf f (p i))]
  simp_rw [joint_weight_mean]
  rw [← E_sum e.P (fun i w => meanFlag (e.u w i) * meanRate (e.v w (p i)))]
  apply E_congr
  intro w
  simpa only [hm,sub_self,zero_pow (by decide : 2 ≠ 0),sum_const_zero,mul_zero,add_zero]
    using price_identity p (e.u w) (e.v w)

theorem matched_reward (p : Equiv.Perm ι) (hm : ∀ w i, e.v w (p i) = e.u w i) (β : ℝ) :
    e.W.E (fun f => ∑ i, (1+β*weightOf f i) * rateOf f (p i)) = e.totalRate + β*e.totalCost := by
  simp only [add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum,
    Equiv.sum_comp p (rateOf _)]
  rw [e.W.E_add,e.W.E_mul,e.rate_eq,matched_cost e p hm]

#print axioms joint_weight_mean
#print axioms matched_reward
end QGap.Perfect
