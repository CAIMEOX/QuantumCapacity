import QuantumCapacity.Coding.Coherent

/-! The encoder of a transmission code may produce a mixed reference-input
state. Conditional entropy concavity bounds that state by optimizing over
pure inputs. In particular the environment of the encoder is never added
to the receiver. -/
noncomputable section
namespace QuantumCapacity.Coding
open QIT
open scoped ComplexOrder MatrixOrder Matrix NNReal

variable {A B R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R]

def spectralVector (ρ : State A) (i : A) : PureVector A where
  amp x := (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix A) x i
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace, dotProduct]
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum,
      unitary_col_normSq_sum, Complex.ofReal_one]

omit [DecidableEq A] in
private theorem weights_one (p : A → ℝ≥0) (h : ∑ i, (p i : ℝ) = 1) : ∑ i, p i = 1 :=
  NNReal.eq ((NNReal.coe_sum _ p).trans h)

def spectrum (ρ : State A) : Ensemble A A where
  probs i := ⟨ρ.pos.isHermitian.eigenvalues i, ρ.pos.eigenvalues_nonneg i⟩
  weights_sum := by
    apply weights_one
    have h := congrArg Complex.re ρ.pos.isHermitian.trace_eq_sum_eigenvalues
    rw [ρ.trace_eq_one] at h
    simpa using! h.symm
  states i := (spectralVector ρ i).state

theorem spectrum_average (ρ : State A) : (spectrum ρ).averageState = ρ := by
  apply State.ext
  refine Eq.trans ?_ ρ.pos.isHermitian.spectral_theorem.symm
  rw [Ensemble.averageState_matrix, Unitary.conjStarAlgAut_apply]
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, Matrix.smul_apply, NNReal.smul_def, Complex.real_smul]
  change (ρ.pos.isHermitian.eigenvalues k : ℂ) *
    ((ρ.pos.isHermitian.eigenvectorUnitary : CMatrix A) i k *
     star ((ρ.pos.isHermitian.eigenvectorUnitary : CMatrix A) j k)) =
    (ρ.pos.isHermitian.eigenvectorUnitary : CMatrix A) i k *
    (ρ.pos.isHermitian.eigenvalues k : ℂ) *
    star ((ρ.pos.isHermitian.eigenvectorUnitary : CMatrix A) j k)
  ring

def imageEnsemble {ι : Type*} [Fintype ι] (C : Channel A B) (E : Ensemble ι A) :
    Ensemble ι B where
  probs := E.probs
  weights_sum := E.weights_sum
  states i := C.applyState (E.states i)

theorem nnreal_smul {X : Type*} (p : ℝ≥0) (M : CMatrix X) :
    p • M = ((p : ℝ) : ℂ) • M := by
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, NNReal.smul_def, Complex.real_smul, smul_eq_mul]

theorem image_average {ι : Type*} [Fintype ι] (C : Channel A B) (E : Ensemble ι A) :
    (imageEnsemble C E).averageState = C.applyState E.averageState := by
  apply State.ext
  change ∑ i, E.probs i • C.map (E.states i).matrix =
    C.map (∑ i, E.probs i • (E.states i).matrix)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [nnreal_smul, nnreal_smul, map_smul]

theorem coherent_mixed_le (N : Channel A B) (ρ : State (R × A)) :
    (((Channel.idChannel R).prod N).applyState ρ).coherentInformation ≤
      N.coherentInformation := by
  let E := imageEnsemble ((Channel.idChannel R).prod N) (spectrum ρ)
  have he : E.averageState = ((Channel.idChannel R).prod N).applyState ρ := by
    unfold E
    rw [image_average, spectrum_average]
  have hw : ∑ i, (E.probs i : ℝ) = 1 := by
    rw [← NNReal.coe_sum, E.weights_sum, NNReal.coe_one]
  rw [← he, State.coherentInformation, neg_le]
  refine le_trans ?_ (State.conditionalEntropy_concave E)
  calc
    -N.coherentInformation = ∑ i, (E.probs i : ℝ) * (-N.coherentInformation) :=
      by rw [← Finset.sum_mul, hw, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (E.prob_nonneg i)
      rw [neg_le]
      exact coherent_pure_le N (spectralVector ρ i)

end QuantumCapacity.Coding
end
