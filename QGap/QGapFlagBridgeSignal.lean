import QGapFlagBridgeIncrement

/-!
# The weak signal matrices after averaging the independent V noise

The physical density at an exposed Y site is singleDensity u (γ Y_j).
The identities include the posterior blocks conditioned on the classical
pair, even at cells of probability zero under the chosen convention.
-/
open Finset Real QGapSignals QGapNoise QGap.Activity
open QGap.Resampling (Flags)
noncomputable section
namespace QGap.FlagBridge.Experiment.Probe

variable {ι Ω A : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω]
  {e : Experiment ι Ω} (q : Probe e)

private lemma one_BSC (u γ : ℝ) (y : Bool) (r c : Fin 2) :
    (∑ b : Bool, (1+γ*spin b)/2 * component u (y == b) r c) =
      singleDensity u (γ*spin y) r c := by
  cases y <;> simp [component,spin,singleDensity] <;> ring_nf
  simp

lemma average_BSC (J : Finset ι) (y : ι → Bool) (r c : Basis ι) :
    (∑ b : ι → Bool, e.μB.mass b * ∏ i,
      if i ∈ J then component q.u (y i == b i) (r i) (c i) else vac (r i) (c i)) =
    ∏ i, if i ∈ J then singleDensity q.u (e.γ * spin (y i)) (r i) (c i)
      else vac (r i) (c i) := by
  let g (i : ι) (b : Bool) := (1+e.γ*spin b)/2 *
    (if i ∈ J then component q.u (y i == b) (r i) (c i) else vac (r i) (c i))
  have hp : (∑ b : ι → Bool, ∏ i, g i (b i)) = ∏ i, ∑ b, g i b := by
    simpa only [Fintype.piFinset_univ] using sum_prod_piFinset (univ : Finset Bool) g
  simp only [μB,Flagged.noise,← prod_mul_distrib]
  change (∑ b : ι → Bool, ∏ i, g i (b i)) = _
  rw [hp]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J
  · simp only [g,h,ite_true,one_BSC]
  simp [g,h,spin]
  ring

def perInput (A J : Finset ι) (w : Ω) : State (ι ⊕ ι) :=
  Matrix.of fun r c =>
    (∏ i, if i ∈ A then component q.t (e.X w i) (r (.inl i)) (c (.inl i))
      else vac (r (.inl i)) (c (.inl i))) *
    (∏ j, if j ∈ J then singleDensity q.u (e.γ * spin (e.Y w j)) (r (.inr j)) (c (.inr j))
      else vac (r (.inr j)) (c (.inr j)))

theorem letterwise (f : Flags ι) (A J : Finset ι)
    (P : Law (Model.Space ι Ω)) (Q : Law Ω)
    (hp : ∀ w, P.p w = Q.p w.1 * e.μB.mass w.2) :
    reset (sites A J) (ensemble P q.θ (symbols (e := e) f)) = average Q (q.perInput A J) := by
  ext r c
  rw [reset_ensemble _ _ _ q.θ_range]
  simp only [average,Matrix.of_apply,Law.E,Law.raw,Fintype.sum_prod_type,hp,
    Fintype.prod_sum_type,left_site,right_site]
  apply sum_congr rfl
  intro w _
  let a := ∏ i, if i ∈ A then component q.t (e.X w i) (r (.inl i)) (c (.inl i))
      else vac (r (.inl i)) (c (.inl i))
  let b (z : ι → Bool) := ∏ j, if j ∈ J then
      component q.u (e.Y w j == z j) (r (.inr j)) (c (.inr j))
      else vac (r (.inr j)) (c (.inr j))
  let v := ∏ j, if j ∈ J then
      singleDensity q.u (e.γ * spin (e.Y w j)) (r (.inr j)) (c (.inr j))
      else vac (r (.inr j)) (c (.inr j))
  change (∑ z, Q.p w * e.μB.mass z * (a * b z)) = Q.p w * (a * v)
  have h : (∑ z, e.μB.mass z * b z) = v :=
    q.average_BSC J (e.Y w) (fun i => r (.inr i)) (fun i => c (.inr i))
  rw [← h,mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem total_physical (f : Flags ι) (A J : Finset ι) :
    reset (sites A J) (q.total f) = average (e.given f) (q.perInput A J) :=
  q.letterwise f A J _ _ (fun _ => rfl)

variable [DecidableEq A]

lemma label_split (Y : Ω → A) (f : Flags ι) (w u : Model.Space ι Ω) :
    (restrict (e.plain f).P (symbolCell (fun v : Model.Space ι Ω => Y v.1)) w).p u =
    (restrict (e.given f) (symbolCell Y) w.1).p u.1 * e.μB.mass u.2 := by
  have hm : (e.plain f).P.mass ((symbolCell (fun v : Model.Space ι Ω => Y v.1)).cell w) =
      (e.given f).mass ((symbolCell Y).cell w.1) := by
    simp only [Law.mass,symbolCell,sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    change (∑ b, if Y a = Y w.1 then (e.given f).p a * e.μB.mass b else 0) = _
    by_cases h : Y a = Y w.1
    · simp only [h,ite_true,← mul_sum,e.μB.total,mul_one]
    simp [h]
  by_cases h : 0 < (e.given f).mass ((symbolCell Y).cell w.1)
  · rw [Activity.restrict,Activity.restrict,dite_eq_left (hm.symm ▸ h),dite_eq_left h]
    have hm' : (e.plain f).P.p u = (e.given f).p u.1 * e.μB.mass u.2 := rfl
    simp only [symbolCell] at hm
    simp only [hm,hm',symbolCell,mem_filter,mem_univ,true_and,div_mul_eq_mul_div,ite_mul,
      zero_mul]
  rw [Activity.restrict,Activity.restrict,dite_eq_right (by rw [hm]; exact h),dite_eq_right h]
  rfl

theorem conditioned_physical (Y : Ω → A) (f : Flags ι) (w : Model.Space ι Ω)
    (a b : Finset ι) :
    reset (sites a b)
      (ensemble (restrict (e.plain f).P (symbolCell (fun v : Model.Space ι Ω => Y v.1)) w)
        q.θ (symbols (e := e) f)) =
      average (restrict (e.given f) (symbolCell Y) w.1) (q.perInput a b) :=
  q.letterwise f a b _ _ (label_split Y f w)

/-- Bob's posterior state, with the independent BSC already averaged
out in each input symbol. This is the same register used to compute
the physical increment. -/
theorem quantumGiven_eq (Y : Ω → A) (f : Flags ι) :
    q.quantumGiven Y f =
    (e.given f).E (fun w => q.H.entropy
      (average (restrict (e.given f) (symbolCell Y) w) (q.perInput ∅ univ))) := by
  unfold quantumGiven
  simp only [q.conditioned_physical,Law.E,Law.raw,Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  have h (b : ι → Bool) : (e.plain f).P.p (w,b) = (e.given f).p w * e.μB.mass b := rfl
  simp only [h,← sum_mul,← mul_sum,e.μB.total,mul_one]

variable [Fintype A]

def bob (Y : Ω → A) :=
  e.entropyF Y + e.W.E (fun f =>
    (e.given f).E (fun w => q.H.entropy
      (average (Activity.restrict (e.given f) (symbolCell Y) w) (q.perInput ∅ univ))))

def eve :=
  e.W.E (fun f => QGapMasks.ev univ (rateOf f) (fun J =>
    QGapMasks.ev univ (q.activation f) (fun a =>
      q.H.entropy (average (e.given f) (q.perInput a J)))))

lemma gap_eq_sub :
    q.averageGap = e.W.E (fun f => q.Hsub f ∅ univ) - q.eve := by
  unfold averageGap eve
  rw [← e.W.E_sub]
  apply e.W.E_congr
  intro f _
  have h (s : Finset ι) (p : ι → ℝ) (g k : Finset ι → ℝ) :
      QGapMasks.ev s p (fun u => g u - k u) =
      QGapMasks.ev s p g - QGapMasks.ev s p k := by
    simp only [QGapMasks.ev,mul_sub,sum_sub_distrib]
  unfold entropyGap
  rw [h,QGapMasks.ev_const]
  simp only [Hsub,q.total_physical]

/-- Both quantum outputs are now mixtures of the one-letter matrices,
and Y can be the pair of the root string and hash. Only the classical
block entropy expansion and the stated matrix rules are external. -/
theorem adjusted_physical (Y : Ω → A) :
    q.adjusted (q.increment Y) = q.bob Y - q.eve - q.averageCorrection -
      e.τ * bitH q.t * e.γ^2 * (e.totalRate + q.β*e.totalCost) := by
  unfold adjusted increment bob
  rw [q.gap_eq_sub]
  simp_rw [show q.quantumGiven Y = fun f =>
    (e.given f).E (fun w => q.H.entropy
      (average (Activity.restrict (e.given f) (symbolCell Y) w) (q.perInput ∅ univ))) from
      funext (q.quantumGiven_eq Y)]
  ring

#print axioms adjusted_physical
#print axioms total_physical
#print axioms conditioned_physical
#print axioms quantumGiven_eq
end QGap.FlagBridge.Experiment.Probe
