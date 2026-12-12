import QGapRel
import QGapRelMarginal
import QGapRelLift

/-!
# Strong subadditivity with a label

For each label i there is a positive semidefinite operator A i on
L × K × F. Forgetting both the classical label and the quantum register F
increases the conditional entropy of L. All logs are natural, weights
are nonnegative, and no trace normalization is needed.
-/
noncomputable section
open Matrix Finset QGapCompiler
open scoped ComplexOrder Kronecker
namespace QGapRel

theorem labelled {W L K F : Type*} [Fintype W] [Fintype L] [DecidableEq L]
    [Fintype K] [DecidableEq K] [Fintype F] [DecidableEq F]
    (w : W → ℝ) (A : W → Matrix (L × K × F) (L × K × F) ℂ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, (A i).PosSemidef) :
    (∑ i, w i * (vn (A i) - vn (trL (A i)))) ≤
      vn (dropMean w A) - vn (trL (dropMean w A)) := by
  have hc := dropMean_psd w A hw ha
  have h := dpi w A (fun i => marginalSpec (ha i)) (dropMean w A) (marginalSpec hc)
    hw ha hc (fun i => marginal_support (ha i)) (marginal_support hc)
    (dropMean_trace w A) (by
      intro s _ _ X
      refine ⟨fun _ => liftF F X, ?_⟩
      simp only [marginalSpec_mat]
      exact (Q_dropMean w A s X).le)
  simp only [D_marginal] at h
  apply neg_le_neg_iff.mp
  simpa only [neg_sub, ← sum_neg_distrib, ← mul_neg] using h

#print axioms labelled
end QGapRel
