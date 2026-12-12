import QGapFlagBridgeLaw
import QGapFourthBridgeRisk

/-!
# Q5. Activity, deletion and insertion of the common mask

We first condition on the physical flag. A reduced model with no previous
exposure is used for a deterministic set of raw X symbols. The actual
model (including U) is then identified by disintegration, even if some
values of U have zero probability.
-/
open Finset QGapMasks QGapNoise QGap.Resampling
open scoped Classical
noncomputable section
namespace QGap.Activity
variable {ι : Type} [DecidableEq ι]

/-- An increasing set function has increasing Bernoulli expectation. -/
lemma ev_incr (s : Finset ι) {p q : ι → ℝ} (hp : Valid p) (hq : Valid q) (h : p ≤ q)
    {F : Finset ι → ℝ} (hf : Monotone F) : ev s p F ≤ ev s q F := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [ev,wt]
  | @insert i s hi ih =>
    rw [ev_insert hi,ev_insert hi]
    have h₀ := ih hf
    have h₁ := ih (F := fun a => F (insert i a)) (fun _ _ e => hf (insert_subset_insert i e))
    have ha : ev s q F ≤ ev s q (fun a => F (insert i a)) :=
      Masks.ev_le hq fun a _ => hf (subset_insert i a)
    linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (hp i).2),
      mul_le_mul_of_nonneg_left h₁ (hp i).1,
      mul_nonneg (sub_nonneg.mpr (h i)) (sub_nonneg.mpr ha)]

lemma active_one {s : Finset ι} {i : ι} (hi : i ∈ s) (p : ι → ℝ) (F : Finset ι → ℝ) :
    ev s p (fun a => if i ∈ a then F (a.erase i) else 0) = p i * ev (s.erase i) p F := by
  have h₀ : ev (s.erase i) p (fun a => if i ∈ a then F (a.erase i) else 0) = 0 := by
    apply sum_eq_zero
    intro a ha
    simp [notMem_mono (mem_powerset.mp ha) (notMem_erase i s)]
  have h₁ : ev (s.erase i) p (fun a => F ((insert i a).erase i)) = ev (s.erase i) p F := by
    refine sum_congr rfl fun a ha => ?_
    simp [erase_eq_of_notMem (notMem_mono (mem_powerset.mp ha) (notMem_erase i s))]
  have he := ev_insert (notMem_erase i s) p (fun a => if i ∈ a then F (a.erase i) else 0)
  rw [insert_erase hi,h₀] at he
  simpa only [mem_insert_self,ite_true,h₁,mul_zero,zero_add] using he

lemma ev_smaller {s : Finset ι} {i : ι} (hi : i ∈ s) {p : ι → ℝ} (hp : Valid p)
    {F : Finset ι → ℝ} (hf : Monotone F) : ev (s.erase i) p F ≤ ev s p F := by
  have ht := ev_insert (notMem_erase i s) p F
  rw [insert_erase hi] at ht
  have he : ev (s.erase i) p F ≤ ev (s.erase i) p (fun a => F (insert i a)) :=
    Masks.ev_le hp fun _ _ => hf (subset_insert ..)
  linarith only [ht,mul_le_mul_of_nonneg_left he (hp i).1]

/-- No conditioning on a positive activation probability is required. -/
theorem common_mask (s : Finset ι) {p q : ι → ℝ} (hp : Valid p) (hq : Valid q) (h : p ≤ q)
    (F : ι → Finset ι → ℝ) (hf : ∀ i, Monotone (F i)) :
    ev s p (fun a => ∑ i ∈ a, F i (a.erase i)) ≤ ∑ i ∈ s, p i * ev s q (F i) := by
  have he : ev s p (fun a => ∑ i ∈ a, F i (a.erase i)) =
      ∑ i ∈ s, ev s p (fun a => if i ∈ a then F i (a.erase i) else 0) := by
    simp only [ev]
    rw [sum_comm (s := s)]
    refine sum_congr rfl fun a ha => ?_
    rw [← mul_sum,sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp ha)]
  rw [he]
  refine sum_le_sum fun i hi => ?_
  rw [active_one hi]
  exact mul_le_mul_of_nonneg_left
    ((ev_smaller hi hp (hf i)).trans (ev_incr s hp hq h (hf i))) (hp i).1

end QGap.Activity

namespace QGap.FlagBridge.Experiment
variable {ι Ω : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω]
  (e : Experiment ι Ω)

/-- Given the public flags only, before adding the independent U. -/
def plain (f : Flags ι) : Model ι Ω where
  base := e.given f
  initial := ⟨fun _ => univ,fun _ => mem_univ _,fun _ _ _ => rfl⟩
  X i w := e.X w i
  Y j w := e.Y w j
  γ := e.γ
  lo := e.γ_lo
  hi := e.γ_hi

def liftU (a : Finset ι) (w : Model.Space ι Ω) : Body ι Ω := ((w.1,a),w.2)

lemma splitU (f : Flags ι) (g : Body ι Ω → ℝ) :
    (e.D.branch f).P.E g = ∑ a, e.μU.mass a * (e.plain f).P.E (fun w => g (liftU a w)) := by
  simp only [QGapNoise.Law.E,QGapNoise.Law.raw,Fintype.sum_prod_type,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun w _ => sum_congr rfl fun t _ => ?_
  simp only [D,plain,liftU,Model.P,Model.bit]
  ring

lemma lift_mem (f : Flags ι) (a b J : Finset ι) (w u : Model.Space ι Ω) :
    liftU b u ∈ ((e.D.branch f).Z ∅ J).cell (liftU a w) ↔
      b = a ∧ u ∈ ((e.plain f).Z a J).cell w := by
  simp [liftU,Model.Z,D,plain,initial,Model.v,Model.x,Model.y,and_assoc]

lemma lift_raw (f : Flags ι) (a J : Finset ι) (w : Model.Space ι Ω) (g : Body ι Ω → ℝ) :
    (e.D.branch f).P.raw (((e.D.branch f).Z ∅ J).cell (liftU a w)) g =
      e.μU.mass a * (e.plain f).P.raw (((e.plain f).Z a J).cell w) (fun u => g (liftU a u)) := by
  have he {A : Type} [Fintype A] [DecidableEq A] (P : QGapNoise.Law A) (c : Finset A) (k : A → ℝ) :
      P.raw c k = P.E (fun u => if u ∈ c then k u else 0) := by
    simp [QGapNoise.Law.E,QGapNoise.Law.raw,mul_ite]
  rw [he,he,e.splitU,sum_eq_single a]
  · simp only [e.lift_mem,true_and]
  · intro b _ hne
    simp only [e.lift_mem,hne,false_and,ite_false,QGapNoise.Law.E_const,mul_zero]
  · simp

lemma lift_bias (f : Flags ι) {a : Finset ι} (ha : e.μU.mass a ≠ 0)
    (J : Finset ι) (w : Model.Space ι Ω) (i : ι) :
    (e.D.branch f).P.bias (((e.D.branch f).Z ∅ J).cell (liftU a w)) ((e.D.branch f).x i) =
      (e.plain f).P.bias (((e.plain f).Z a J).cell w) ((e.plain f).x i) := by
  have hm := e.lift_raw f a J w (fun _ => 1)
  simp only [QGapNoise.Law.raw,mul_one] at hm
  unfold QGapNoise.Law.bias QGapNoise.Law.μ QGapNoise.Law.mass
  rw [e.lift_raw,hm,mul_div_mul_left _ _ ha]
  rfl

def power (f : Flags ι) (i : ι) (J a : Finset ι) :=
  (e.plain f).P.pred2 ((e.plain f).Z a J) ((e.plain f).x i)

lemma power_mono (f : Flags ι) (i : ι) (J : Finset ι) : Monotone (e.power f i J) := by
  intro a b hab
  have grow (c : Finset ι) : e.power f i J a ≤ e.power f i J (c ∪ a) := by
    induction c using Finset.induction_on with
    | empty => simp
    | @insert j c _ ih =>
      apply ih.trans
      rw [insert_union,power,power,Model.Z_X]
      exact QGapNoise.Law.pred2_mono ..
  simpa [union_eq_left.mpr hab] using grow b

/-- Equality with the same normalized posterior second moment as in Q7–Q10. -/
theorem power_U (f : Flags ι) (i : ι) (J : Finset ι) :
    (e.D.branch f).H univ i ∅ J =
      ev univ (fun _ => 2*e.τ) (e.power f i J) / Fintype.card ι := by
  rw [Model.H,QGapNoise.Law.pred2,splitU,ev,card_univ]
  have hu : (univ : Finset ι).powerset = univ := by ext; simp
  rw [hu]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  change _ = e.μU.mass a * e.power f i J a
  by_cases h : e.μU.mass a = 0
  · rw [h,zero_mul,zero_mul]
  unfold power QGapNoise.Law.pred2
  simp only [e.lift_bias f h]

#print axioms QGap.Activity.common_mask
#print axioms power_U

end QGap.FlagBridge.Experiment
