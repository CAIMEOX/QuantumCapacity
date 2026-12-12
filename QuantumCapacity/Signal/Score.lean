import QuantumCapacity.Signal.Letter

/-! Equation (2) evaluated on the actual flag and weak-signal registers,
for an arbitrary joint law on the input data. The public label entropy
cancels before the two conditional entropies are expanded. -/
noncomputable section
namespace QuantumCapacity.Signal

open QIT QGap.Activity QGapNoise QGap.FlagBridge Finset QuantumCapacity.Entropy
open QGap.Resampling (Flags)
set_option synthInstance.maxSize 2048

variable {I Ω A : Type} [Fintype I] [LinearOrder I] [Fintype Ω] [Fintype A] [DecidableEq A]
  {e : Experiment I Ω} (q : e.Probe) (Y : Ω → A)

def Genuine : Prop :=
  ∀ M, q.H.entropy M = S (complexify M)

def payload (U J : Finset I) (w : Ω) : QIT.State (Quantum I) where
  matrix := density (params q) (values e w) U J
  pos := (density_valid q U J w).1
  trace_eq_one := (density_valid q U J w).2

theorem perInput_average (P : Law Ω) (U J : Finset I) :
    mix P (fun w => density (params q) (values e w) U J) =
      complexify (average P (q.perInput U J)) := by
  ext i j
  simp only [mix, density_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    complexify, average, Matrix.map_apply, Matrix.of_apply, Law.E, Law.raw,
    Complex.ofReal_sum, Complex.ofReal_mul]

theorem bob_flag (h : Genuine q) (f : Flags I) :
    S (mix (e.given f) (fun w => label (Y w) (density (params q) (values e w) ∅ univ))) =
    (e.given f).E (fun w =>
      -Real.log ((e.given f).mass ((symbolCell Y).cell w)) / Real.log 2 +
      q.H.entropy (average (QGap.Activity.restrict (e.given f) (symbolCell Y) w)
        (q.perInput ∅ univ))) := by
  rw [show (fun w => label (Y w) (density (params q) (values e w) ∅ univ)) =
    (fun w => label (Y w) (payload q ∅ univ w).matrix) from rfl, label_entropy]
  refine (e.given f).E_congr fun w _ => ?_
  rw [posterior_at, h, ← S_state, real_average (payload q ∅ univ) (density_eq q ∅ univ)]

theorem bob_average (h : Genuine q) :
    (recordAverage q).E (fun r => S (mix (e.given r.1)
      (fun w => label (Y w) (density (params q) (values e w) ∅ univ)))) = q.bob Y := by
  let G (f : Flags I) := S (mix (e.given f)
    (fun w => label (Y w) (density (params q) (values e w) ∅ univ)))
  have hrec : (recordAverage q).E (fun r => G r.1) = e.W.E G := by
    simp only [Law.E,Law.raw,recordAverage,Fintype.sum_prod_type, ← sum_mul, ← mul_sum,
      mask_sum, mul_one]
  refine hrec.trans ?_
  unfold G
  simp_rw [bob_flag q Y h, Law.E_add]
  rw [Experiment.Probe.bob, QGap.Perfect.entropyF_formula]
  have he (x : ℝ) : -x / Real.log 2 = (-(Real.log 2)⁻¹)*x := by ring
  simp only [he, Law.E_mul]

theorem eve_average (h : Genuine q) :
    (recordAverage q).E (fun r => S (mix (e.given r.1)
      (fun w => density (params q) (values e w) r.2.2 r.2.1))) = q.eve := by
  simp_rw [perInput_average, ← h _]
  simp only [Law.E,Law.raw,recordAverage,Fintype.sum_prod_type,maskWeight,Experiment.Probe.eve,
    QGapMasks.ev, powerset_univ, mul_sum,mul_assoc]
  rfl

theorem score (h : Genuine q) :
    S (mix (input e) (fun w => bob (params q) (values e w) (Y w))) -
    S (mix (input e) (fun w => eve (params q) (values e w))) =
      q.bob Y - q.eve := by
  let F := fun w (_ : Record I) => label (Y w) (density (params q) (values e w) ∅ univ)
  let G := fun w (r : Record I) => density (params q) (values e w) r.2.2 r.2.1
  let p := fun w => frequency (params q) (values e w)
  let post := fun r : Record I => e.given r.1
  have hB (r : Record I) : ValidState (mix (post r) (fun w => F w r)) :=
    mix_valid _ _ fun w => label_valid _ (density_valid _ _ _ w)
  have hE (r : Record I) : ValidState (mix (post r) (fun w => G w r)) :=
    mix_valid _ _ fun w => density_valid _ _ _ w
  change S (mix (input e) (fun w => tagged (p w) (F w))) -
    S (mix (input e) (fun w => tagged (p w) (G w))) = _
  rw [mix_tagged _ p F (recordAverage q) post (record_bayes q),
      mix_tagged _ p G (recordAverage q) post (record_bayes q),
      tagged_difference _ _ _ hB hE, Law.E_sub]
  exact congrArg₂ (· - ·) (bob_average q Y h) (eve_average q h)

#print axioms score
end QuantumCapacity.Signal
end
