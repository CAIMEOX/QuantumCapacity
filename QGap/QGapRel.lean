import QGapRelPath
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A finite-dimensional spectral data processing inequality

The lifting assumption concerns only quadratic trace expressions for
test matrices. The test matrix and parameter may determine the lift.
Neither matrix nor the family of weights needs to have total mass one.
-/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QGapRel
variable {W Z Y : Type*} [Fintype W] [Fintype Z] [DecidableEq Z]
    [Fintype Y] [DecidableEq Y]

theorem dpi (w : W → ℝ) (A : W → Matrix Z Z ℂ) (T : W → Spec Z)
    (C : Matrix Y Y ℂ) (R : Spec Y)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, (A i).PosSemidef) (hc : C.PosSemidef)
    (hs : ∀ i, support (A i) (T i)) (hr : support C R)
    (ht : C.trace.re = ∑ i, w i * (A i).trace.re)
    (hl : ∀ s : ℝ, 0 < s → s < 1 → ∀ X : Matrix Y Y ℂ,
      ∃ U : W → Matrix Z Z ℂ,
        Q s C R.mat X ≤ ∑ i, w i * Q s (A i) (T i).mat (U i)) :
    D hc R ≤ ∑ i, w i * D (ha i) (T i) := by
  have hS (s : ℝ) (h : s ∈ Set.Ioo (0:ℝ) 1) :
      S s (spec hc) R ≤ ∑ i, w i * S s (spec (ha i)) (T i) := by
    obtain ⟨X,hX⟩ := Q_attained (spec hc) R h.1 h.2
    rw [spec_mat] at hX
    obtain ⟨U,hU⟩ := hl s h.1 h.2 X
    rw [← hX]
    refine hU.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i))
    have hu := Q_le (spec (ha i)) (T i) (U i) h.1 h.2
    rwa [spec_mat] at hu
  let f (s : ℝ) := (∑ i, w i * F (ha i) (T i) s) - F hc R s
  let g (s : ℝ) := (∑ i, w i * ((S s (spec (ha i)) (T i) - (A i).trace.re) / (1-s))) -
    (S s (spec hc) R - C.trace.re) / (1-s)
  have hfc : ContinuousOn f (Set.Icc (0:ℝ) 1) := by
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun i _ => ?_) (F_continuous hc R hr)
    exact continuousOn_const.mul (F_continuous (ha i) (T i) (hs i))
  have hfd (s : ℝ) (h : s ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt f (g s) s := by
    refine HasDerivAt.fun_sub (HasDerivAt.fun_sum fun i _ => ?_) (F_deriv hc R hr h)
    exact (F_deriv (ha i) (T i) (hs i) h).const_mul (w i)
  obtain ⟨s,h,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hfc hfd
  have hg : 0 ≤ g s := by
    dsimp only [g]
    rw [ht]
    simp only [← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (sub_le_sub (hS s h) le_rfl) (sub_nonneg.mpr h.2.le))
  rw [he] at hg
  simpa only [f, F_zero, F_one, mul_zero, sum_const_zero, sub_zero, div_one, sub_nonneg] using hg

#print axioms dpi
end QGapRel
