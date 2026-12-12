import QGapPerfectScatter
import QGapPerfectScore

/-!
# Full physical increment

The flag-conditioned entropy equals the one-call conditional entropy times
the number of calls. Identifiers give their full entropy in addition.
-/
open Finset Real QGap.Activity QGap.FlagBridge QGap.FlagBridge.Experiment
open QGap.Resampling (Flags)
open QGapHash (Code applyCode)
noncomputable section
namespace QGap.Perfect

section Arbitrary
variable {ι Ω Z : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω] [Fintype Z] [DecidableEq Z]
  {e : Experiment ι Ω} (q : Probe e) (s : Entropy) (hs : Agrees s q.H) (Y : Ω → Z)
include hs

omit [Fintype Z] in
lemma conditional_bits (f : Flags ι) :
    q.quantumGiven Y f =
      (e.given f).E (fun w => s.bits
       (average (restrict (e.given f) (symbolCell Y) w) (q.perInput ∅ univ))) := by
  rw [q.quantumGiven_eq]
  refine (e.given f).E_congr fun w _ => hs _ ?_
  rw [← q.conditioned_physical Y f (w,fun _ => false) ∅ univ]
  exact reset_physical _ _ _ q.θ_range _

omit [Fintype Z] [DecidableEq Z] in
lemma total_bits (f : Flags ι) :
    q.Hsub f ∅ univ = s.bits (average (e.given f) (q.perInput ∅ univ)) := by
  unfold Probe.Hsub
  rw [← q.total_physical]
  exact hs _ (reset_physical _ _ _ q.θ_range _)

lemma increment_eq : q.increment Y =
    e.W.E (fun f => cq s (e.given f) Y (q.perInput ∅ univ)) := by
  rw [Probe.increment,entropyF_formula]
  simp_rw [show q.quantumGiven Y = _ from funext (conditional_bits q s hs Y),
    total_bits q s hs,cq,QGapNoise.Law.E_sub,QGapNoise.Law.E_add]
  have h (a : ℝ) : -a / log 2 = (-(log 2)⁻¹)*a := by ring
  simp only [h,QGapNoise.Law.E_mul]

end Arbitrary

variable {ι K A C I J : Type} [Fintype ι] [LinearOrder ι] [Fintype K] [Nonempty K]
  [Fintype A] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
  (l : Levels) (p : Equiv.Perm ι) (tag : K → ι → A)
  (o : C × I ≃ ι) (M : Code I J) (q : Probe (experiment l p tag))
  (s : Entropy)

lemma hash_increment (hs : Agrees s q.H) : q.increment (via (hashAll o M)) =
    Fintype.card C * oneCall s q.u l.γ M := by
  rw [increment_eq q s hs]
  simp only [scattered_cq l p tag o M q s, QGapNoise.Law.E_const]

variable {V : Type} [Fintype V] [DecidableEq V] (k : ℕ)
    (tables : (V → Bits k) → ι → A) (Q : Probe (experiment l p tables))

theorem full_increment (hs : Agrees s Q.H) :
    Q.increment (withRoot (hashAll o M)) =
      (Fintype.card V : ℝ) * k + Fintype.card C * oneCall s Q.u l.γ M := by
  rw [increment_bits l p (hashAll o M) k tables Q,hash_increment l p tables o M Q s hs]

theorem score13 (hs : Agrees s Q.H) (hw : Winter s) (htu : Q.t < Q.u)
    (he : 0 ≤ QGapSignals.remainder Q.t Q.u)
    {v : ℝ} (hc : QGapHash.cost Q.u l.γ M < v) (hv : 0 < v) (hv' : v < 1/2) :
    (Fintype.card V : ℝ)*k + Fintype.card C * (Fintype.card J -
      (2*v*Fintype.card J + (1+v)*QGapSignals.bitH (v/(1+v)))) -
      2*(experiment l p tables).τ*QGapSignals.bitH Q.t*l.γ^2*
      QGapSignals.remainder Q.t Q.u*Fintype.card ι ≤
    Q.bob (withRoot (hashAll o M)) - Q.eve + QGap.Resampling.E (experiment l p tables).P Q.charge := by
  rw [← Q.score_eq]
  apply le_trans _ (signal_loss l p tables Q s hs htu he _)
  rw [full_increment l p o M s k tables Q hs]
  exact sub_le_sub (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (certified s hw ⟨Q.hu.le,Q.hu'.le.trans (by norm_num)⟩
      (by rw [abs_of_nonneg l.γ_lo]; exact l.γ_hi.le) M hc hv hv') (Nat.cast_nonneg _))) le_rfl

#print axioms increment_eq
#print axioms full_increment
#print axioms score13
end QGap.Perfect
