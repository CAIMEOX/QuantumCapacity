import QuantumCapacity.Blocks.Grid
import QuantumCapacity.Entropy.Winter

/-! Convert a bound on every point of the mesh to an error strictly
below half a bit for coherent information of the whole block. The small
system in the conditional entropy estimate is the entire reference. -/
noncomputable section
namespace QuantumCapacity.Blocks
open QGapCompiler QCut
open scoped ComplexOrder Matrix
set_option maxHeartbeats 800000

def resolution (D R : ℕ) : ℕ := 12 * (D+1) * D^2 * (32*R)^2

theorem resolution_ge {D R : ℕ} (hd : 0 < D) (hr : 0 < R) :
    12 * (D+1) ≤ resolution D R :=
  (Nat.le_mul_of_pos_right _ (by positivity : 0 < D^2)).trans
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (32*R)^2))

theorem resolution_bound {D R : ℕ} (hd : 0 < D) (hr : 0 < R) :
    (D:ℝ)^2 * (6*((D:ℝ)+1)/resolution D R) ≤ Rational.tolerance R := by
  unfold resolution Rational.tolerance
  push_cast
  field_simp
  norm_num

private theorem trace_bound {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : QIT.CMatrix I) {t : ℝ} (ht : 0 ≤ t) (he : ∀ i j, ‖M i j‖ ≤ t) :
    QIT.traceNorm M ≤ (Fintype.card I:ℝ)^2 * t := by
  have hb := Rational.hs_bound ht he
  have hu := QIT.traceNorm_sq_le_card_mul_hilbertSchmidtSq M
  rw [QIT.hilbertSchmidtSq,Matrix.star_eq_conjTranspose,Matrix.trace_mul_comm,
    QGapCollision.hs_trace_re] at hu
  have hd : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α := I))
  have hd' : (Fintype.card I:ℝ) ≤ (Fintype.card I:ℝ)^2 := by nlinarith
  have hh := (hu.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans
    (mul_le_mul_of_nonneg_right hd' (sq_nonneg _))
  apply (le_abs_self _).trans
  rw [← abs_of_nonneg (show 0 ≤ (Fintype.card I:ℝ)^2 * t by positivity), ← sq_le_sq]
  exact hh.trans_eq (by ring)

private theorem state_distance {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (ρ σ : QIT.State I) {R : ℕ} (hr : 0 < R)
    (h : ∀ i j, ‖ρ.matrix i j - σ.matrix i j‖ ≤
      6*(Fintype.card I + 1:ℝ) / resolution (Fintype.card I) R) :
    Coding.dist ρ σ ≤ Rational.tolerance R := by
  have ht := (trace_bound (ρ.matrix-σ.matrix)
    (by positivity : (0:ℝ) ≤ 6*(Fintype.card I + 1:ℝ) / resolution (Fintype.card I) R) h).trans
    (resolution_bound Fintype.card_pos hr)
  unfold Coding.dist QIT.State.normalizedTraceDistance QIT.normalizedTraceDistance QIT.traceNormDistance
  have hp : 0 ≤ Rational.tolerance R := by unfold Rational.tolerance; positivity
  linarith

private theorem half_bit {d : ℕ} (hd : 0 < d) :
    QIT.afwContinuityModulus d (Rational.tolerance d) < 1/2 := by
  have h := Rational.small_cost hd
  rw [QIT.afwContinuityModulus,Entropy.bitH_eq,QIT.log2]
  unfold continuityCost bits at h
  linarith

variable (x : ChoiCode) (n : ℕ)

abbrev Ref (x : ChoiCode) (n : ℕ) := Fin n → x.In
def meshSize (x : ChoiCode) (n : ℕ) :=
  resolution (Fintype.card (Ix x n)) (Fintype.card (Ref x n))
abbrev Net (x : ChoiCode) (n : ℕ) := Ix x n → Point (meshSize x n)

theorem reference_cover (hj : Channel x.matrix) (M : Inputs n x.In) :
    ∃ w : Net x n, 0 < mass (val ∘ w) ∧
      |referenceInfo x.matrix (pureM (val ∘ w)) - referenceInfo x.matrix M.val| < 1/2 := by
  let e := (Equiv.refl (Ref x n)).prodCongr (Operational.pack x.In n)
  have hd : 0 < Fintype.card (Ref x n) := Fintype.card_pos
  obtain ⟨w,hw,hvw⟩ := mesh M (d := meshSize x n) (resolution_ge Fintype.card_pos hd)
  refine ⟨w,hw,?_⟩
  obtain ⟨ψ,hψ⟩ := (Operational.tests_iff e _).mp M.property
  obtain ⟨φ,hφ⟩ := (Operational.tests_iff e _).mp (pureM_valid _ hw)
  have hdist : Coding.dist φ.state ψ.state ≤ Rational.tolerance (Fintype.card (Ref x n)) := by
    rw [← Coding.dist_reindex e.symm]
    apply state_distance _ _ hd
    intro i j
    simp only [QIT.State.reindex_matrix, Equiv.symm_symm,← hφ,← hψ]
    exact hvw i j
  have hu := (Coding.dist_right (hj.toQIT.tensorPower n) φ.state ψ.state).trans hdist
  have hb := coherentInformation_continuity _ _ _ hu
  rw [hφ,hψ]
  have he (χ : QIT.PureVector (Ref x n × QIT.TensorPower x.In n)) :
      referenceInfo x.matrix (χ.state.matrix.submatrix e e) =
        (hj.toQIT.tensorPower n).coherentInformationFor χ := by
    simpa only [Channel.toQIT_choi] using
      Operational.referenceInfo_eq hj.toQIT n (Equiv.refl (Ref x n)) χ
  rw [he,he]
  exact hb.trans_lt (half_bit hd)

end QuantumCapacity.Blocks
end
