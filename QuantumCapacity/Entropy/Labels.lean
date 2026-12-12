import QuantumCapacity.Entropy.Principles
import QGapPerfectPacking
import QGapCompilerPerfect

/-! A classical label on a finite ensemble. The conditional state on
a zero-mass fibre is immaterial, but the corresponding matrix block is
exactly zero. All logarithms in the interface are base two. -/
noncomputable section
namespace QuantumCapacity.Entropy
open QIT QGap.Activity QGapNoise Finset
open scoped Classical

variable {X Z I : Type} [Fintype X] [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
  (P : Law X) (g : X → Z)

def fibre (z : Z) := Finset.univ.filter fun x => g x = z

def labels : Law Z where
  p z := P.mass (fibre g z)
  nn z := sum_nonneg fun x _ => P.nn x
  total := by
    simp only [Law.mass, fibre, sum_filter]
    rw [sum_comm]
    simpa using P.total

theorem label_expectation (f : Z → ℝ) :
    (labels P g).E f = P.E (fun x => f (g x)) := by
  simp only [Law.E, Law.raw, labels, Law.mass, fibre, sum_mul, sum_filter]
  rw [sum_comm]
  simp

def posterior (z : Z) : Law X :=
  if hp : 0 < (labels P g).p z then
    { p := fun x => if g x = z then P.p x / (labels P g).p z else 0
      nn := fun x => by split; exact div_nonneg (P.nn x) hp.le; exact le_rfl
      total := by
        rw [← sum_filter, ← sum_div]
        exact div_self hp.ne' }
  else P

theorem posterior_at (x : X) : posterior P g (g x) = restrict P (symbolCell g) x := by
  by_cases h : 0 < (labels P g).p (g x)
  · have h' : 0 < P.mass ((symbolCell g).cell x) := h
    rw [posterior, dite_eq_left h, QGap.Activity.restrict, dite_eq_left h']
    congr 1
    funext y
    simp [symbolCell, labels, fibre]
  · have h' : ¬ 0 < P.mass ((symbolCell g).cell x) := h
    rw [posterior, dite_eq_right h, QGap.Activity.restrict, dite_eq_right h']

theorem posterior_mass (z : Z) (x : X) :
    (labels P g).p z * (posterior P g z).p x = if g x = z then P.p x else 0 := by
  by_cases h : 0 < (labels P g).p z
  · rw [posterior, dite_eq_left h]
    by_cases hx : g x = z <;> simp [hx, mul_div_cancel₀ _ h.ne']
  · have hz := le_antisymm (le_of_not_gt h) ((labels P g).nn z)
    rw [hz, zero_mul]
    split
    · next he =>
      exact (le_antisymm (le_of_not_gt fun hp =>
        h (he ▸ P.pos_cell (symbolCell g) hp)) (P.nn x)).symm
    · exact rfl

variable {A : Type} [Fintype A] [DecidableEq A] (ρ : X → QIT.State A)

def grouped : Ensemble Z A :=
  lawEnsemble (labels P g) fun z => (lawEnsemble (posterior P g z) ρ).averageState

theorem grouped_block (z : Z) (i j : A) :
    ((grouped P g ρ).probs z : ℂ) * ((grouped P g ρ).states z).matrix i j =
      ∑ x, if g x = z then (P.p x : ℂ) * (ρ x).matrix i j else 0 := by
  change (((labels P g).p z : ℝ) : ℂ) * (lawEnsemble (posterior P g z) ρ).averageState.matrix i j = _
  rw [law_average, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, posterior_mass]
  split <;> simp

theorem grouped_average : (grouped P g ρ).averageState = (lawEnsemble P ρ).averageState := by
  apply QIT.State.ext
  ext i j
  rw [Ensemble.averageState_matrix, Matrix.sum_apply, law_average]
  have hh (z : Z) : ((grouped P g ρ).probs z • ((grouped P g ρ).states z).matrix) i j =
      ∑ x, if g x = z then (P.p x : ℂ) * (ρ x).matrix i j else 0 := by
    rw [Coding.nnreal_smul, Matrix.smul_apply, smul_eq_mul]
    exact grouped_block P g ρ z i j
  simp only [hh]
  rw [sum_comm]
  simp

theorem grouped_entropy :
    (grouped P g ρ).cqState.vonNeumann =
    P.E (fun x => -Real.log (P.mass ((symbolCell g).cell x)) / Real.log 2 +
      (lawEnsemble (restrict P (symbolCell g) x) ρ).averageState.vonNeumann) := by
  let f (z : Z) := -Real.log ((labels P g).p z) / Real.log 2 +
      (lawEnsemble (posterior P g z) ρ).averageState.vonNeumann
  have hh : P.E (fun x => f (g x)) = _ := label_expectation P g f |>.symm
  have he : (grouped P g ρ).cqState.vonNeumann = (labels P g).E f := by
    rw [QIT.State.cqState_vonNeumann, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    change -xlog2 ((labels P g).p z) + (labels P g).p z *
      (lawEnsemble (posterior P g z) ρ).averageState.vonNeumann = (labels P g).p z * f z
    rw [xlog_eq]
    unfold f
    ring
  rw [he, ← hh]
  refine P.E_congr fun x _ => ?_
  unfold f
  rw [posterior_at]
  rfl

variable {M : X → QGap.Activity.State I} (σ : X → QIT.State (Basis I))
  (hs : ∀ x, (σ x).matrix = complexify (M x))
include hs

theorem real_average (P : Law X) :
    (lawEnsemble P σ).averageState.matrix = complexify (average P M) := by
  ext i j
  rw [law_average]
  simp only [hs, complexify, Matrix.map_apply, average, Matrix.of_apply,
    Law.E, Law.raw, Complex.ofReal_sum, Complex.ofReal_mul]

theorem cq_eq :
    QGap.Perfect.cq QGapCompiler.perfectEntropy P g M =
      (grouped P g σ).cqState.conditionalEntropy := by
  have h (L : Law X) :
      QGapCompiler.perfectEntropy.bits (average L M) = (lawEnsemble L σ).averageState.vonNeumann := by
    change S (complexify (average L M)) = _
    rw [← real_average σ hs L, S_state]
  rw [QIT.State.conditionalEntropy, grouped_entropy, Ensemble.cqState_marginalB_eq_averageState,
    grouped_average, QGap.Perfect.cq, h]
  simp_rw [h]

theorem cq_blocks :
    (grouped P g σ).cqState.matrix =
    QIT.Classical.blockDiagonal (fun z => QGapCompiler.asComplex
      (Matrix.of (QGap.Perfect.cqBlock P g M z))) := by
  rw [QIT.Classical.cqState_eq_blockDiagonal]
  refine congrArg QIT.Classical.blockDiagonal (funext fun z => ?_)
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, grouped_block, QGapCompiler.asComplex_apply]
  simp only [hs, complexify, Matrix.map_apply, QGap.Perfect.cqBlock, Matrix.of_apply,
    Law.E, Law.raw, QGapHash.hit, Complex.ofReal_sum, Complex.ofReal_mul]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

end QuantumCapacity.Entropy
end
