import QGapRelDefs

/-!
# Spectral weights, support and trace identities for relative entropy
-/
noncomputable section
open Matrix Finset QGapCompiler QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapRel
variable {Z : Type*} [Fintype Z] [DecidableEq Z]
    {A : Matrix Z Z ℂ} (ha : A.PosSemidef) (T : Spec Z)

theorem spec_mat : (spec ha).mat = A := by
  conv_rhs => rw [ha.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

theorem Spec.mat_psd (P : Spec Z) : P.mat.PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  exact Complex.zero_le_real.mpr (P.nonneg i)

lemma overlap_total (i : Z) :
    ∑ j, Complex.normSq (overlap (spec ha) T j i) = 1 :=
  (rotated_blocks (fun _ : Unit => A) (fun _ => ha) T.V T.inv).unit () i

def weight (P T : Spec Z) (i j : Z) :=
  Complex.normSq (overlap P T j i) * P.q i

lemma weight_nonneg (P T : Spec Z) (i j : Z) : 0 ≤ weight P T i j :=
  mul_nonneg (Complex.normSq_nonneg _) (P.nonneg i)

lemma weight_sum (i : Z) : ∑ j, weight (spec ha) T i j = (spec ha).q i := by
  simp only [weight, ← sum_mul, overlap_total, one_mul]

lemma weight_trace :
    ∑ i, ∑ j, weight (spec ha) T i j = A.trace.re := by
  simp only [weight_sum]
  exact total_eigs ha.isHermitian

lemma weight_diag (j : Z) :
    ∑ i, weight (spec ha) T i j = ((T.Vᴴ * A * T.V) j j).re := by
  have h := (rotated_blocks (fun _ : Unit => A) (fun _ => ha) T.V T.inv).diagonal () j
  rw [h]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma weight_zero (hs : support A T) (i j : Z) (hj : T.q j = 0) :
    weight (spec ha) T i j = 0 := by
  have h := (weight_diag ha T j).trans (hs j hj)
  exact (sum_eq_zero_iff_of_nonneg (fun k _ => weight_nonneg (spec ha) T k j)).mp h i (mem_univ _)

theorem D_eq :
    D ha T = -vn A - ∑ j, ((T.Vᴴ * A * T.V) j j).re * Real.log (T.q j) := by
  change (∑ i, ∑ j, weight (spec ha) T i j *
    (Real.log ((spec ha).q i) - Real.log (T.q j))) = _
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · simp only [← sum_mul, weight_sum, vn_eq ha.isHermitian, QGapProjection.entropy, neg_neg]
    rfl
  · rw [sum_comm]
    simp only [← sum_mul, weight_diag]

#print axioms D_eq
end QGapRel
