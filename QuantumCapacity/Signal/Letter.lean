import QuantumCapacity.Signal.Average
import QGapFeeProduct

/-! The two signals before the linear fee. The public records are separate
physical copies of a probability law, not side information at the encoder.
No input distribution is needed to define a single letter. -/
noncomputable section
namespace QuantumCapacity.Signal
open QIT QGap.Activity QGapNoise QGapSignals QGap.FlagBridge Finset
open QGap.Resampling (Flags pmass)
open QGap.Readback.Tags (meanFlag)

structure Parameters where
  t : ℝ
  u : ℝ
  γ : ℝ
  τ : ℝ
  β : ℝ

structure Values (I : Type) where
  X : I → Bool
  Y : I → Bool
  u : I → ℚ
  v : I → ℚ

abbrev Record (I : Type) := Flags I × Finset I × Finset I
abbrev Quantum (I : Type) := Basis (I ⊕ I)
abbrev Bob (I A : Type) := (Quantum I × A) × Record I
abbrev Eve (I : Type) := Quantum I × Record I

section Raw
variable {I A : Type} [Fintype I] [DecidableEq I] [DecidableEq A]
  (a : Parameters) (x : Values I)

def probabilities (j : Bool × I) := meanFlag (if j.1 then x.v j.2 else x.u j.2)
def activation (f : Flags I) (i : I) := a.τ * (1 + a.β * weightOf f i)
def maskWeight (r : Record I) :=
  QGapMasks.wt univ (rateOf r.1) r.2.1 * QGapMasks.wt univ (activation a r.1) r.2.2
def frequency (r : Record I) := pmass (probabilities x) r.1 * maskWeight a r

def density (U J : Finset I) : CMatrix (Quantum I) :=
  complexify (Matrix.of fun r c =>
    (∏ i, if i ∈ U then component a.t (x.X i) (r (.inl i)) (c (.inl i))
      else vac (r (.inl i)) (c (.inl i))) *
    (∏ i, if i ∈ J then singleDensity a.u (a.γ * spin (x.Y i)) (r (.inr i)) (c (.inr i))
      else vac (r (.inr i)) (c (.inr i))))

def bob (z : A) : CMatrix (Bob I A) :=
  tagged (frequency a x) (fun _ => label z (density a x ∅ univ))
def eve : CMatrix (Eve I) :=
  tagged (frequency a x) (fun r => density a x r.2.2 r.2.1)

lemma mask_sum (f : Flags I) : ∑ J, ∑ U, maskWeight a (f,J,U) = 1 := by
  have hw (p : I → ℝ) : ∑ t, QGapMasks.wt univ p t = 1 := by
    simpa only [powerset_univ] using QGapMasks.wt_sum univ p
  simp only [maskWeight, ← mul_sum, hw, mul_one]

lemma frequency_sum : ∑ r, frequency a x r = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, frequency, ← mul_sum, mask_sum, mul_one]
  exact QGap.Resampling.product_normalized (probabilities x) id Function.injective_id

end Raw

section Input
variable {I Ω A : Type} [Fintype I] [LinearOrder I] [Fintype Ω] [Fintype A] [DecidableEq A]
  (e : Experiment I Ω)

def input : Law Ω := ⟨e.P.mass,e.P.nonneg,e.P.total⟩
def values (w : Ω) : Values I := ⟨e.X w,e.Y w,e.u w,e.v w⟩

variable {e} (q : e.Probe)
def params : Parameters := ⟨q.t,q.u,e.γ,e.τ,q.β⟩

theorem density_eq (U J : Finset I) (w : Ω) :
    density (params q) (values e w) U J = complexify (q.perInput U J w) := rfl

theorem density_physical (U J : Finset I) (w : Ω) : Physical (q.perInput U J w) := by
  classical
  let P : Law Ω := {
    p := fun v => if w = v then 1 else 0
    nn := fun _ => by split <;> norm_num
    total := by simp }
  let R : Law (Model.Space I Ω) := {
    p := fun z => P.p z.1 * e.μB.mass z.2
    nn := fun z => mul_nonneg (P.nn _) (e.μB.nonneg _)
    total := by simp only [Fintype.sum_prod_type, ← mul_sum, e.μB.total, mul_one, P.total] }
  have h : average P (q.perInput U J) = q.perInput U J w := by
    ext i j
    simp [average, Law.E, Law.raw, P, ite_mul]
  rw [← h, ← q.letterwise (fun _ => false) U J R P (fun _ => rfl)]
  exact reset_physical _ _ _ q.θ_range _

theorem density_valid (U J : Finset I) (w : Ω) :
    ValidState (density (params q) (values e w) U J) := by
  obtain ⟨ρ,hρ⟩ := Entropy.physical_state (density_physical q U J w)
  rw [density_eq, ← hρ]
  exact ⟨ρ.pos,ρ.trace_eq_one⟩

theorem mask_nonneg (r : Record I) : 0 ≤ maskWeight (params q) r := by
  have h : QGapMasks.Valid (q.activation r.1) := fun i =>
    ⟨(q.activation_range _ i).1, (q.activation_range _ i).2.trans e.τ_hi⟩
  have hg : QGapMasks.Valid (rateOf r.1) := fun i =>
    ⟨(by linarith [(rate_bounds r.1 i).1]), by linarith [(rate_bounds r.1 i).2]⟩
  exact mul_nonneg (QGapMasks.wt_nonneg hg _ _) (QGapMasks.wt_nonneg h _ _)

def recordLaw (w : Ω) : Law (Record I) where
  p := frequency (params q) (values e w)
  nn r := mul_nonneg (prod_nonneg fun i _ =>
    (QGap.Resampling.coin_pos (p := e.flags.prob w i)
      (by linarith [e.flags.low w i]) (by linarith [e.flags.high w i]) (r.1 i)).le)
        (mask_nonneg q r)
  total := frequency_sum _ _

theorem bob_valid (w : Ω) (z : A) : ValidState (bob (params q) (values e w) z) :=
  tagged_valid (recordLaw q w) _ fun _ => label_valid z (density_valid q ∅ univ w)

theorem eve_valid (w : Ω) : ValidState (eve (params q) (values e w)) :=
  tagged_valid (recordLaw q w) _ fun _ => density_valid q _ _ w

def recordAverage : Law (Record I) where
  p r := e.W.p r.1 * maskWeight (params q) r
  nn r := mul_nonneg (e.W.nn _) (mask_nonneg q r)
  total := by
    simp only [Fintype.sum_prod_type, ← mul_sum, mask_sum, mul_one, e.W.total]

theorem record_bayes (w : Ω) (r : Record I) :
    (input e).p w * frequency (params q) (values e w) r =
      (recordAverage q).p r * (e.given r.1).p w := by
  rw [recordAverage, frequency]
  dsimp only
  rw [mul_right_comm (e.W.p r.1), e.bayes, ← mul_assoc]
  rfl

end Input
end QuantumCapacity.Signal
end
