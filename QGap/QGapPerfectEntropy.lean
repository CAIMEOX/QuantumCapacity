import QGapPerfect
import QGapPerfectPairs

/-!
# The root contribution in the presence of the entire hash

The hash may be any deterministic function of the complete data vector. The
posterior quantum state is unchanged by also observing the identifier vector.
No entropy property of the matrix functional is used in this cancellation.
-/

open Finset Real QGap.Resampling QGap.FlagBridge QGap.FlagBridge.Experiment QGap.Activity
noncomputable section
namespace QGap.Perfect
variable {ι K A B Ω : Type} [Fintype ι] [LinearOrder ι] [Fintype K] [Nonempty K]
  [Fintype A] [DecidableEq K] [DecidableEq B]
  (l : Levels) (p : Equiv.Perm ι) (tag : K → ι → A)

section General
variable [Fintype Ω] [Fintype B] (e : Experiment ι Ω) (Y : Ω → B)

omit [Fintype B] in
lemma joint_given (f : Flags ι) (b : B) :
    joint (sample e.P e.flags) Prod.snd (fun w => Y w.1) f b =
      e.W.p f * (e.given f).E (fun w => if Y w = b then 1 else 0) := by
  simp only [joint, E, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true, QGapNoise.Law.E, QGapNoise.Law.raw, mul_sum,
    e.bayes]

lemma entropyF_formula : e.entropyF Y =
    -(e.W.E (fun f => (e.given f).E (fun w => log
      ((e.given f).mass ((symbolCell Y).cell w))))) / log 2 := by
  have hm (f : Flags ι) : marginal (sample e.P e.flags) Prod.snd (fun w => Y w.1) f =
      e.W.p f := by
    simp only [marginal, joint_given, ← mul_sum]
    rw [← (e.given f).E_sum univ (fun w b => if Y w = b then 1 else 0)]
    simp [QGapNoise.Law.E_const]
  simp only [entropyF,condH,hm,joint_given]
  congr 2
  unfold QGapNoise.Law.E QGapNoise.Law.raw
  refine sum_congr rfl fun f _ => ?_
  simp only [mul_div_cancel_left₀ _ (e.W_pos f).ne',mul_assoc,← mul_sum]
  congr 1
  simp only [sum_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_comm]
  simp [symbolCell,QGapNoise.Law.mass,sum_filter]
end General

def via (h : (ι → Bool) → B) (w : Source K ι) := h w.2.1

def withRoot (h : (ι → Bool) → B) (w : Source K ι) := (w.1,h w.2.1)

variable (h : (ι → Bool) → B)

lemma tagged_E (f : Flags ι) (k : K) (g : (ι → Bool) → ℝ) :
    ((experiment l p tag).given f).E (fun w => if w.1 = k then g w.2.1 else 0) =
    (Fintype.card K : ℝ)⁻¹ * ((experiment l p tag).given f).E (fun w => g w.2.1) := by
  rw [given_E l p tag f (fun r x => if r = k then g x else 0),
    given_E l p tag f (fun _ => g), E_const]
  rw [E, sum_eq_single k]
  · simp [uniform]
  · intro a _ ha
    simp [ha,E_const]
  · simp

lemma tagged_raw (f : Flags ι) (w : Source K ι) (g : (ι → Bool) → ℝ) :
    ((experiment l p tag).given f).raw ((symbolCell (withRoot h)).cell w) (fun u => g u.2.1) =
    (Fintype.card K : ℝ)⁻¹ * ((experiment l p tag).given f).raw
      ((symbolCell (via h)).cell w) (fun u => g u.2.1) := by
  have hh := tagged_E l p tag f w.1 (fun x => if h x = h w.2.1 then g x else 0)
  simp only [QGapNoise.Law.raw, symbolCell, sum_filter]
  simpa only [QGapNoise.Law.E, QGapNoise.Law.raw, via, withRoot, Prod.mk.injEq,
    mul_ite, mul_zero, ite_and] using! hh

lemma tagged_mass (f : Flags ι) (w : Source K ι) :
    ((experiment l p tag).given f).mass ((symbolCell (withRoot h)).cell w) =
    (Fintype.card K : ℝ)⁻¹ * ((experiment l p tag).given f).mass ((symbolCell (via h)).cell w) := by
  simpa only [QGapNoise.Law.raw, mul_one,QGapNoise.Law.mass] using
    tagged_raw l p tag h f w (fun _ => 1)


lemma entropyF_split [Fintype B] :
    (experiment l p tag).entropyF (withRoot h) =
    log (Fintype.card K) / log 2 + (experiment l p tag).entropyF (via h) := by
  let e := experiment l p tag
  have hc : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hlog (f : Flags ι) :
      (e.given f).E (fun w => log ((e.given f).mass ((symbolCell (withRoot h)).cell w))) =
      -log (Fintype.card K) +
      (e.given f).E (fun w => log ((e.given f).mass ((symbolCell (via h)).cell w))) := by
    rw [← (e.given f).E_const (-log ↑(Fintype.card K)), ← (e.given f).E_add]
    refine (e.given f).E_congr fun w hw => ?_
    rw [tagged_mass l p tag h f w, log_mul (inv_ne_zero hc)
      ((e.given f).pos_cell _ hw).ne',log_inv]
  rw [entropyF_formula,entropyF_formula]
  unfold e at hlog
  simp_rw [hlog]
  rw [(experiment l p tag).W.E_add,(experiment l p tag).W.E_const]
  ring

variable (q : Probe (experiment l p tag))

lemma posterior_split (f : Flags ι) (w : Source K ι)
    (hw : 0 < ((experiment l p tag).given f).p w) (L J : Finset ι) :
    average (restrict ((experiment l p tag).given f) (symbolCell (withRoot h)) w) (q.perInput L J) =
    average (restrict ((experiment l p tag).given f) (symbolCell (via h)) w) (q.perInput L J) := by
  have hc : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext r c
  let g (x : ι → Bool) := ∏ i, observed q.t q.u l.γ (i ∈ L) (p i ∈ J)
    (pairIndex p r i) (pairIndex p c i) (x i)
  simp only [average, Matrix.of_apply,entry_fixed,restrict_E _ _ hw,QGapNoise.Law.μ]
  rw [tagged_raw l p tag h f w g,tagged_mass,mul_div_mul_left _ _ (inv_ne_zero hc)]

lemma quantum_split [Fintype B] : q.quantumGiven (withRoot h) = q.quantumGiven (via h) := by
  funext f
  rw [q.quantumGiven_eq,q.quantumGiven_eq]
  exact QGapNoise.Law.E_congr _ fun w hw => congrArg q.H.entropy
    (posterior_split l p tag h q f w hw ∅ univ)

theorem increment_split [Fintype B] :
    q.increment (withRoot h) = log (Fintype.card K) / log 2 + q.increment (via h) := by
  unfold Probe.increment
  rw [entropyF_split,quantum_split]
  ring

theorem increment_bits [Fintype B] {V : Type} [Fintype V] [DecidableEq V] (k : ℕ)
    (tables : (V → Bits k) → ι → A) (Q : Probe (experiment l p tables)) :
    Q.increment (withRoot h) = (Fintype.card V : ℝ) * k + Q.increment (via h) := by
  rw [increment_split]
  congr 1
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,log_pow]
  field_simp [ln2.ne']

#print axioms entropyF_formula
#print axioms posterior_split
#print axioms increment_bits
end QGap.Perfect
