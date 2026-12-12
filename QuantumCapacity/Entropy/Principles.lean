import QuantumCapacity.Entropy.Regions
import QuantumCapacity.Entropy.Spectrum

/-! Discharge the two quantum entropy inputs of Q5. Conditional entropy
concavity applies to the same ensemble as the pointwise data-processing
inequality. No party receives the classical observation used in the proof. -/
noncomputable section
namespace QuantumCapacity.Entropy

open QIT QGap.Activity Finset
variable {I W : Type} [DecidableEq I] [Fintype I] [Fintype W]

def restrictedH (A : Finset I) (ρ : QIT.State (Basis I)) : ℝ :=
  ((restrictChannel A).applyState ρ).vonNeumann

theorem restrictedH_eq (A : Finset I) {M : QGap.Activity.State I} (ρ : QIT.State (Basis I))
    (h : ρ.matrix = complexify M) :
    restrictedH A ρ = S (complexify (reset A M)) := by
  rw [restrictedH, ← S_state]
  change S ((restrictChannel A).map ρ.matrix) = _
  rw [h, restrict_reset]

theorem region_cond {D K : Finset I} (hd : Disjoint D K) (ρ : QIT.State (Basis I)) :
    ((region D K).applyState ρ).conditionalEntropy =
      restrictedH (D ∪ K) ρ - restrictedH K ρ := by
  rw [State.conditionalEntropy, region_marginal hd]
  congr 1
  exact isometry_entropy (splitIso D) ((restrictChannel (D ∪ K)).applyState ρ)

theorem cond_monotone {D K J : Finset I} (hd : Disjoint D K) (hj : J ⊆ K)
    (ρ : QIT.State (Basis I)) :
    ((region D K).applyState ρ).conditionalEntropy ≤
      ((region D J).applyState ρ).conditionalEntropy := by
  rw [← shrink hj hd]
  exact neg_le_neg_iff.mp (Coding.coherent_decode_le _ _)

theorem labelled (P : QGapNoise.Law W) (ρ : W → QIT.State (Basis I)) (A B : Finset I) :
    let μ := (lawEnsemble P ρ).averageState
    P.E (fun w => restrictedH (A ∪ B) (ρ w)) + restrictedH (A ∩ B) μ ≤
      restrictedH A μ + P.E (fun w => restrictedH B (ρ w)) := by
  classical
  intro μ
  let D := A \ B
  have hd : Disjoint D B := sdiff_disjoint
  have hj : A ∩ B ⊆ B := inter_subset_right
  have hu : D ∪ B = A ∪ B := by ext i; simp [D]
  have hi : D ∪ (A ∩ B) = A := by ext i; simp [D]; tauto
  let f := fun w => ((region D B).applyState (ρ w)).conditionalEntropy
  let g := fun w => ((region D (A ∩ B)).applyState (ρ w)).conditionalEntropy
  have hm : P.E f ≤ P.E g := P.E_mono fun w _ => cond_monotone hd hj (ρ w)
  have hc : P.E g ≤ ((region D (A ∩ B)).applyState μ).conditionalEntropy := by
    have h := State.conditionalEntropy_concave
      (Coding.imageEnsemble (region D (A ∩ B)) (lawEnsemble P ρ))
    rw [Coding.image_average] at h
    exact h
  have h := hm.trans hc
  unfold f at h
  simp only [region_cond hd, region_cond (hd.mono_right hj), hu, hi, P.E_sub] at h
  linarith

theorem labelled_real (P : QGapNoise.Law W) (M : W → QGap.Activity.State I)
    (h : ∀ w, Physical (M w)) (A B : Finset I) :
    P.E (fun w => S (complexify (reset (A ∪ B) (M w)))) +
      S (complexify (reset (A ∩ B) (average P M))) ≤
      S (complexify (reset A (average P M))) +
        P.E (fun w => S (complexify (reset B (M w)))) := by
  choose ρ hρ using fun w => physical_state (h w)
  have hm : (lawEnsemble P ρ).averageState.matrix = complexify (average P M) := by
    ext i j
    rw [law_average]
    simp only [hρ, complexify, Matrix.map_apply, average, Matrix.of_apply,
      QGapNoise.Law.E, QGapNoise.Law.raw, Complex.ofReal_sum, Complex.ofReal_mul]
  simpa only [restrictedH_eq _ _ hm, restrictedH_eq _ _ (hρ _)] using labelled P ρ A B

/-- The entropy functional used by the signal score really is von Neumann
entropy in bits. Both spectral and labelled obligations have proofs. -/
def matrixEntropy (I : Type) [Fintype I] [DecidableEq I] : MatrixEntropy I where
  bits := S
  qubit B t x hi ht _ hp := single_entropy B t x hi ht hp
  labelled P M h _ A B := labelled_real P M (fun w => (h w).1) A B

theorem signal_entropy {M : QGap.Activity.State I} {ρ : QIT.State (Basis I)}
    (h : ρ.matrix = complexify M) :
    (matrixEntropy I).S M = ρ.vonNeumann := by
  change S (complexify M) = _
  rw [← h, S_state]

#print axioms matrixEntropy
#print axioms labelled_real

end QuantumCapacity.Entropy
end
