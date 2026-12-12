import QuantumCapacity.Entropy.Winter
import QGapCompilerAlgebraic

/-! Entropy of a common classical flag, including flags of probability zero.
The cancellation is an identity of finite block matrices. -/
noncomputable section
namespace QuantumCapacity.Signal
open QIT QGapCompiler QGapNoise QuantumCapacity.Entropy Finset
open scoped Matrix ComplexOrder MatrixOrder

variable {Ω Z A B : Type} [Fintype Ω] [Fintype Z] [DecidableEq Z]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def ValidState (X : CMatrix A) : Prop := X.PosSemidef ∧ X.trace = 1

def mix (P : Law Ω) (X : Ω → CMatrix A) := ∑ w, (P.p w : ℂ) • X w

omit [DecidableEq A] in
lemma mix_valid (P : Law Ω) (X : Ω → CMatrix A) (h : ∀ w, ValidState (X w)) :
    ValidState (mix P X) := by
  refine ⟨Matrix.posSemidef_sum _ fun w _ =>
    (h w).1.smul (show (0:ℂ) ≤ (P.p w:ℂ) by exact_mod_cast P.nn w), ?_⟩
  simp only [mix, Matrix.trace_sum, Matrix.trace_smul, fun w => (h w).2, smul_eq_mul,
    mul_one, ← Complex.ofReal_sum, P.total, Complex.ofReal_one]

def tagged (p : Z → ℝ) (F : Z → CMatrix A) :=
  Matrix.blockDiagonal fun z => (p z : ℂ) • F z

omit [DecidableEq A] in
lemma blocks_pos {F : Z → CMatrix A} (h : ∀ z, (F z).PosSemidef) :
    (Matrix.blockDiagonal F).PosSemidef := by
  classical
  let U := Matrix.blockDiagonal fun z => QGapCompiler.rootFactor (F z)
  have hu : U * Uᴴ = Matrix.blockDiagonal F := by
    rw [show U = _ from rfl, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    exact congrArg Matrix.blockDiagonal (funext fun z => rootFactor_gram (h z))
  exact hu ▸ Matrix.posSemidef_self_mul_conjTranspose U

omit [DecidableEq A] in
lemma tagged_valid (P : Law Z) (F : Z → CMatrix A) (h : ∀ z, ValidState (F z)) :
    ValidState (tagged P.p F) := by
  constructor
  · exact blocks_pos fun z =>
      (h z).1.smul (show (0:ℂ) ≤ (P.p z:ℂ) by exact_mod_cast P.nn z)
  simp only [tagged, Matrix.trace_blockDiagonal, Matrix.trace_smul, fun z => (h z).2,
    smul_eq_mul, mul_one, ← Complex.ofReal_sum, P.total, Complex.ofReal_one]

omit [Fintype A] [DecidableEq A] in
theorem mix_tagged (P : Law Ω) (p : Ω → Z → ℝ) (F : Ω → Z → CMatrix A)
    (Q : Law Z) (post : Z → Law Ω) (h : ∀ w z, P.p w * p w z = Q.p z * (post z).p w) :
    mix P (fun w => tagged (p w) (F w)) =
    tagged Q.p (fun z => mix (post z) (fun w => F w z)) := by
  ext ⟨i,z⟩ ⟨j,t⟩
  by_cases he : z = t
  · subst t
    simp only [mix, tagged, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.blockDiagonal_apply_eq, Finset.mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, h, Complex.ofReal_mul]
  · simp [mix, tagged, Matrix.sum_apply, Matrix.smul_apply, Matrix.blockDiagonal_apply_ne _ _ _ he]

lemma vn_zero (A : Type) [Fintype A] [DecidableEq A] : vn (0 : CMatrix A) = 0 := by
  have h := vn_scale (0 : CMatrix A) Matrix.PosSemidef.zero (c := 2) (by norm_num)
  simp only [smul_zero, Matrix.trace_zero, Complex.zero_re, mul_zero, zero_mul, sub_zero] at h
  linarith

theorem tagged_difference (P : Law Z) (F : Z → CMatrix A) (G : Z → CMatrix B)
    (hf : ∀ z, ValidState (F z)) (hg : ∀ z, ValidState (G z)) :
    S (tagged P.p F) - S (tagged P.p G) = P.E (fun z => S (F z) - S (G z)) := by
  have hp (z : Z) : (0:ℂ) ≤ (P.p z : ℂ) := by exact_mod_cast P.nn z
  unfold S tagged bits
  rw [vn_blocks _ (fun z => (hf z).1.smul (hp z)),
    vn_blocks _ (fun z => (hg z).1.smul (hp z)),
    Finset.sum_div, Finset.sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rcases (P.nn z).eq_or_lt with hz | hz
  · simp [← hz, vn_zero]
  rw [vn_scale _ (hf z).1 hz, vn_scale _ (hg z).1 hz, (hf z).2, (hg z).2]
  ring

/-- Attach the deterministic classical label to the state. -/
def label (z : Z) (M : CMatrix A) : CMatrix (A × Z) :=
  Matrix.blockDiagonal fun t => if z = t then M else 0

omit [DecidableEq A] in
theorem label_valid (z : Z) {M : CMatrix A} (h : ValidState M) : ValidState (label z M) := by
  constructor
  · apply blocks_pos
    intro t
    split
    · exact h.1
    · exact Matrix.PosSemidef.zero
  simp [label, Matrix.trace_blockDiagonal, apply_ite Matrix.trace, h.2]

theorem label_mix (P : Law Ω) (g : Ω → Z) (ρ : Ω → QIT.State A) :
    mix P (fun x => label (g x) (ρ x).matrix) =
      ((grouped P g ρ).cqState.reindex (Equiv.prodComm Z A)).matrix := by
  ext ⟨i,z⟩ ⟨j,t⟩
  rw [State.reindex_matrix, Matrix.submatrix_apply, QIT.Classical.cqState_eq_blockDiagonal]
  let G := grouped P g ρ
  let L := fun a => (G.probs a : ℂ) • (G.states a).matrix
  change _ = QIT.Classical.block (QIT.Classical.blockDiagonal L) z t i j
  by_cases ht : z = t
  · subst t
    rw [QIT.Classical.blockDiagonal_block_self]
    unfold L G
    rw [Matrix.smul_apply, smul_eq_mul, grouped_block]
    simp only [mix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, label,
      Matrix.blockDiagonal_apply_eq]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  · rw [QIT.Classical.blockDiagonal_block_ne _ ht]
    simp [mix, Matrix.sum_apply, Matrix.smul_apply, label, Matrix.blockDiagonal_apply_ne _ _ _ ht]

theorem label_entropy (P : Law Ω) (g : Ω → Z) (ρ : Ω → QIT.State A) :
    S (mix P (fun x => label (g x) (ρ x).matrix)) =
      P.E (fun x => -Real.log (P.mass ((QGap.Activity.symbolCell g).cell x)) / Real.log 2 +
        (lawEnsemble (posterior P g (g x)) ρ).averageState.vonNeumann) := by
  rw [label_mix, S_state, State.vonNeumann_reindex, grouped_entropy]
  simp_rw [posterior_at]

end QuantumCapacity.Signal
end
