import QGapCompilerRetain

/-! The classical flags are explicit orthogonal direct sums. This proves
the entropy cancellation at zero and positive probabilities alike. -/
noncomputable section
open Matrix Finset QGapProjection
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section FlagSpectra
variable {O Z : Type*} [Fintype O] [DecidableEq O] [Fintype Z] [DecidableEq Z]

lemma vn_blocks (G : O → Matrix Z Z ℂ) (hg : ∀ o, (G o).PosSemidef) :
    vn (blockDiagonal G) = ∑ o, vn (G o) := by
  let U : O → Matrix Z Z ℂ := fun o => (hg o).isHermitian.eigenvectorUnitary
  let p := fun o => (hg o).isHermitian.eigenvalues
  have hu : (blockDiagonal U)ᴴ * blockDiagonal U = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg blockDiagonal (funext fun o => Unitary.coe_star_mul_self
      (hg o).isHermitian.eigenvectorUnitary)
  have eq : blockDiagonal G = blockDiagonal U *
      QGapCollision.ref (fun i : Z × O => p i.2 i.1) * (blockDiagonal U)ᴴ := by
    have hd : QGapCollision.ref (fun i : Z × O => p i.2 i.1) =
        blockDiagonal fun o => QGapCollision.ref (p o) := by
      rw [QGapCollision.ref, ← blockDiagonal_diagonal (fun o i => (p o i : ℂ))]
      rfl
    rw [hd, blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun o => (hg o).isHermitian.spectral_theorem)
  rw [eq, vn_form _ _ hu (fun i => (hg i.2).eigenvalues_nonneg i.1)]
  rw [entropy, Fintype.sum_prod_type, sum_comm, ← sum_neg_distrib]
  exact sum_congr rfl fun o _ => (vn_eq (hg o).isHermitian).symm

lemma vn_scale (A : Matrix Z Z ℂ) (ha : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    vn ((c : ℂ) • A) = c * vn A - c * A.trace.re * Real.log c := by
  let U : Matrix Z Z ℂ := ha.isHermitian.eigenvectorUnitary
  let p := ha.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have eq : (c : ℂ) • A = U * QGapCollision.ref (fun i => c * p i) * Uᴴ := by
    have hd : QGapCollision.ref (fun i => c * p i) = (c : ℂ) • QGapCollision.ref p := by
      ext i j
      simp only [QGapCollision.ref, Matrix.diagonal_apply, Matrix.smul_apply,
        Complex.ofReal_mul, smul_eq_mul, mul_ite, mul_zero]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun M => (c : ℂ) • M) ha.isHermitian.spectral_theorem
  rw [eq, vn_form _ _ hu (fun i => mul_nonneg hc.le (ha.eigenvalues_nonneg i)),
    vn_eq ha.isHermitian]
  have h (i : Z) : c * p i * Real.log (c * p i) =
      c * (p i * Real.log (p i)) + c * (p i * Real.log c) := by
    by_cases he : p i = 0
    · simp [he]
    rw [Real.log_mul hc.ne' he]
    ring
  rw [entropy, entropy]
  unfold p at h
  simp only [h, sum_add_distrib, ← mul_sum, ← sum_mul, total_eigs]
  ring

end FlagSpectra

section Flags
variable {O Z R T : Type*} [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

/-- Each complete random table r is uniform. The measurement result o
has its actual probability in the trace of the corresponding matrix. -/
def flagged (G : R → O → Matrix Z Z ℂ) : Matrix (Z × (R × O)) (Z × (R × O)) ℂ :=
  blockDiagonal fun ro => (uniform ro.1 : ℂ) • G ro.1 ro.2

theorem flag_cancel [Nonempty R] (A : R → O → Matrix Z Z ℂ) (B : R → O → Matrix T T ℂ)
    (ha : ∀ r o, (A r o).PosSemidef) (hb : ∀ r o, (B r o).PosSemidef)
    (he : ∀ r o, (A r o).trace = (B r o).trace) :
    vn (flagged A) - vn (flagged B) =
      QGapCollision.avg (fun r => actual (A r)) - QGapCollision.avg (fun r => actual (B r)) := by
  have hn (r : R) : 0 < uniform r := by unfold uniform; positivity
  have hm (r : R) : (0 : ℂ) ≤ uniform r := Complex.nonneg_iff.mpr ⟨(hn r).le,rfl⟩
  rw [flagged, flagged, vn_blocks _ (fun ro : R × O => (ha ro.1 ro.2).smul (hm ro.1)),
    vn_blocks _ (fun ro : R × O => (hb ro.1 ro.2).smul (hm ro.1)), Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← avg_uw, ← avg_uw, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [actual, actual, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun o _ => ?_
  rw [vn_scale _ (ha r o) (hn r), vn_scale _ (hb r o) (hn r), piece, piece, he]
  ring

#print axioms flag_cancel
end Flags

section Joint
variable {I O C Y B E P : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype C] [Fintype Y] [Fintype B] [Fintype E] [Fintype P]
    (w : O → ℝ) (W : O → Y → C → ℂ) (L : ℝ)

def Joint (u : E → (I → C) → B × P → ℂ) (v : B → (I → C) → E × P → ℂ) :=
  ∀ i x j p, u i x (j,p) = v j x (i,p)

variable {u : E → (I → C) → B × P → ℂ} {v : B → (I → C) → E × P → ℂ}

omit [Fintype B] [Fintype E] [Fintype O] [Fintype P] [Fintype Y] in
theorem joint_output (h : Joint u v) (o : I → O) (e : E) (b : B) (a : I → Y) (p : P) :
    tracedAmp w W L u o e (a,b,p) = retainedAmp w W L v o (b,a) (e,p) := by
  unfold Joint at h
  simp only [tracedAmp, retainedAmp, Matrix.of_apply, h]

omit [Fintype O] in
theorem joint_law (h : Joint u v) (o : I → O) :
    (retain w W L v o).trace = (forget w W L u o).trace := by
  simp only [retain, forget, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, joint_output w W L h]
  conv_lhs => enter [2,b]; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

#print axioms joint_output
#print axioms joint_law
end Joint
end QGapCompiler
