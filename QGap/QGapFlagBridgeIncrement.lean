import QGapFlagBridgeSSA
import QGapActivityCaps

/-!
# Bob's actual increment for a classical key and hash

The entropy of a block diagonal label is the Shannon entropy of the
label plus the weighted entropies of its conditional states. Apply this
identity given the public flags. The extra public masks have probabilities
depending only on those flags, so the same blocks occur for each such
mask. This file starts at that entropy expansion.
-/
open Finset Real QGapSignals QGapNoise
open QGap.Resampling (Flags)
noncomputable section

namespace QGap.Activity
variable {I W A : Type} [Fintype I] [DecidableEq I] [Fintype W]

/-- Ordinary entropy concavity is the empty-intersection case of
the same labelled SSA used for the estimate on a single site. -/
lemma MatrixEntropy.concavity (H : MatrixEntropy I) (P : Law W) (Z : Obs W)
    (t : I → ℝ) (X : I → W → Bool) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (A : Finset I) :
    P.E (fun w => H.S (reset A (ensemble (restrict P Z w) t X))) ≤
      H.S (reset A (ensemble P t X)) := by
  let M (w : W) := ensemble (restrict P Z w) t X
  have havg : average P M = ensemble P t X := recover P Z t X
  have ha : Admissible (average P M) := havg.symm ▸ admissible_ensemble P t X ht
  have hs := H.labelled P M (fun _ => admissible_ensemble _ _ _ ht) ha A ∅
  rw [havg,union_empty,inter_empty] at hs
  simp only [M, reset_empty _ _ _ ht,Law.E_const] at hs
  exact le_of_add_le_add_right hs

def symbolCell [DecidableEq A] (y : W → A) : Obs W where
  cell w := univ.filter fun u => y u = y w
  mem w := by simp
  same w u h := by
    obtain ⟨_,he⟩ := mem_filter.mp h
    rw [he]

end QGap.Activity

namespace QGap.FlagBridge.Experiment.Probe
open QGap.Activity
variable {ι Ω A B : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω]
  {e : Experiment ι Ω} (q : Probe e) [Fintype A] [DecidableEq A]

/-- For fixed F, Bob has all V sites. Average the quantum entropy over
the posterior cells of the newly supplied classical symbol. -/
def quantumGiven (Y : Ω → A) (f : Flags ι) :=
  let P := (e.plain f).P
  let cell := symbolCell (fun w : Model.Space ι Ω => Y w.1)
  P.E fun w => q.H.entropy (reset (sites ∅ univ)
    (ensemble (restrict P cell w) q.θ (symbols (e := e) f)))

/-- Increment after revealing Y. In the application Y is the pair
of the root string and the hash of the entire X string. -/
def increment (Y : Ω → A) :=
  e.entropyF Y + e.W.E (q.quantumGiven Y) - e.W.E (fun f => q.Hsub f ∅ univ)

variable [Nonempty ι] (H : MatrixEntropy (ι ⊕ ι))

theorem increment_le (hH : q.H = H.principles) (Y : Ω → A) :
    q.increment Y ≤ e.entropyF Y := by
  rw [increment,sub_le_iff_le_add,add_le_add_iff_left]
  refine e.W.E_mono fun f _ => ?_
  unfold quantumGiven Hsub
  simp only [hH]
  exact H.concavity (e.plain f).P (symbolCell (fun w : Model.Space ι Ω => Y w.1))
    q.θ (symbols (e := e) f) q.θ_range (sites ∅ univ)

#print axioms increment_le
end QGap.FlagBridge.Experiment.Probe
