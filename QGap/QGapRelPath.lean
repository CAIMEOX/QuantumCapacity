import QGapRelMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# From the variational maximum to the relative entropy

Every zero-mass term is the constant zero function, including at both
endpoints. On every remaining term both eigenvalues are positive, by
the support hypothesis. Only the open interval uses division by 1 - s.
-/
noncomputable section
open Matrix Finset QGapCompiler
open scoped ComplexOrder
namespace QGapRel

def along (s p q : ℝ) (u : ℂ) : ℝ :=
  Complex.normSq u * p * (Real.log (denom s p q) - Real.log q)

lemma along_deriv {s p q : ℝ} {u : ℂ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : q = 0 → Complex.normSq u * p = 0) :
    HasDerivAt (fun t => along t p q u)
      (Complex.normSq u * p * ((p-q) / denom s p q)) s := by
  by_cases hw : Complex.normSq u * p = 0
  · simpa only [along, hw, zero_mul] using hasDerivAt_const s (0 : ℝ)
  have hp' : 0 < p := lt_of_le_of_ne hp fun h => hw (by rw [← h, mul_zero])
  have hq' : 0 < q := lt_of_le_of_ne hq fun h => hw (hz h.symm)
  have hd : 0 < denom s p q := by
    rcases hs.1.eq_or_lt with h|h
    · simp [denom, ← h, hq']
    · exact add_pos_of_pos_of_nonneg (mul_pos h hp')
        (mul_nonneg (sub_nonneg.mpr hs.2) hq)
  have h : HasDerivAt (fun t => denom t p q) (p-q) s := by
    simpa only [denom, one_mul, neg_mul, sub_eq_add_neg] using
      ((hasDerivAt_id' s).mul_const p).fun_add (((hasDerivAt_id' s).const_sub 1).mul_const q)
  exact ((h.log hd.ne').sub_const (Real.log q)).const_mul _

lemma along_deriv_open {s p q : ℝ} {u : ℂ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : q = 0 → Complex.normSq u * p = 0) :
    HasDerivAt (fun t => along t p q u)
      ((value s p q u - Complex.normSq u * p) / (1-s)) s := by
  have h := along_deriv (Set.Ioo_subset_Icc_self hs) hp hq hz
  have e : Complex.normSq u * p * ((p-q) / denom s p q) =
      (value s p q u - Complex.normSq u * p) / (1-s) := by
    rcases hp.eq_or_lt with he|hp'
    · simp [value, ← he]
    have hd : 0 < denom s p q := add_pos_of_pos_of_nonneg (mul_pos hs.1 hp')
      (mul_nonneg (sub_nonneg.mpr hs.2.le) hq)
    have hs' : 0 < 1-s := sub_pos.mpr hs.2
    unfold value
    field_simp
    unfold denom
    ring
  rw [e] at h
  exact h

variable {Z : Type*} [Fintype Z] [DecidableEq Z]
    {A : Matrix Z Z ℂ} (ha : A.PosSemidef) (T : Spec Z)

def F (ha : A.PosSemidef) (T : Spec Z) (s : ℝ) : ℝ :=
  ∑ i, ∑ j, along s ((spec ha).q i) (T.q j) (overlap (spec ha) T j i)

lemma F_zero : F ha T 0 = 0 := by simp [F, along, denom]

lemma F_one : F ha T 1 = D ha T := by simp [F, along, denom, D]

lemma F_continuous (hs : support A T) :
    ContinuousOn (F ha T) (Set.Icc (0:ℝ) 1) := by
  unfold F
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  intro s h
  exact (along_deriv h ((spec ha).nonneg i) (T.nonneg j)
    (u := overlap (spec ha) T j i) (weight_zero ha T hs i j)).continuousAt.continuousWithinAt

lemma F_deriv (hs : support A T) {s : ℝ} (h : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (F ha T) ((S s (spec ha) T - A.trace.re) / (1-s)) s := by
  unfold F S
  rw [← weight_trace ha T]
  simp only [← sum_sub_distrib, sum_div]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  exact along_deriv_open h ((spec ha).nonneg i) (T.nonneg j) (weight_zero ha T hs i j)

#print axioms F_continuous
#print axioms F_deriv
end QGapRel
