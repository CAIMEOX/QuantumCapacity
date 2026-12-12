import QGapCollision
import QGapRetain

/-! Spectral estimates used by the compiler. All logarithms in this file
are natural. The matrices may have nontrivial kernels. -/
noncomputable section
open Matrix Finset QGapProjection QGapCollision
open scoped ComplexConjugate ComplexOrder Kronecker
namespace QGapCompiler

section Spectral
variable {Z O : Type*} [Fintype Z] [DecidableEq Z]

/-- Entropy on positive matrices. Only the Hermitian branch is used. -/
def vn (M : Matrix Z Z ℂ) : ℝ := by
  classical
  exact if h : M.IsHermitian then entropy h.eigenvalues else 0

lemma vn_eq {M : Matrix Z Z ℂ} (h : M.IsHermitian) : vn M = entropy h.eigenvalues := by
  simp [vn, h]

lemma total_eigs {M : Matrix Z Z ℂ} (h : M.IsHermitian) :
    ∑ i, h.eigenvalues i = M.trace.re := by
  rw [h.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_re _

/-- Decompose in a common comparison basis V but retain the canonical
eigenvalues of the original matrices. -/
lemma rotated_blocks (A : O → Matrix Z Z ℂ) (ha : ∀ o, (A o).PosSemidef)
    (V : Matrix Z Z ℂ) (hv : V * Vᴴ = 1) :
    Blocks (fun o => (Vᴴ * A o * V))
      (fun o => (ha o).isHermitian.eigenvalues)
      (fun o => (Vᴴ * ((ha o).isHermitian.eigenvectorUnitary : Matrix Z Z ℂ))) := by
  let U : O → Matrix Z Z ℂ := fun o => (ha o).isHermitian.eigenvectorUnitary
  refine ⟨fun o => (ha o).eigenvalues_nonneg, ?_, ?_⟩
  · intro o a b
    have hu : (U o)ᴴ * U o = 1 := Unitary.coe_star_mul_self _
    have he : (Vᴴ * U o)ᴴ * (Vᴴ * U o) = 1 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ V Vᴴ, hv, Matrix.mul_one, hu]
    have e := congrArg (fun N : Matrix Z Z ℂ => N a b) he
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.one_apply] using e
  · intro o i j
    have he : Vᴴ * A o * V = Vᴴ * U o * ref (ha o).isHermitian.eigenvalues * (Vᴴ * U o)ᴴ := by
      conv_lhs => rw [(ha o).isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rfl
    rw [he, Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [ref, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_comm ((Vᴴ * U o) i a)]

variable [Fintype O]

lemma rotated_marginal (A : O → Matrix Z Z ℂ) (w : O → ℝ) (M : Matrix Z Z ℂ)
    (he : ∑ o, (w o : ℂ) • A o = M) (h : M.IsHermitian) :
    let V : Matrix Z Z ℂ := h.eigenvectorUnitary
    Marginal w (fun o => (Vᴴ * A o * V)) id h.eigenvalues := by
  intro V
  have hV : ∑ o, (w o : ℂ) • (Vᴴ * A o * V) = ref h.eigenvalues := by
    rw [← spectral_diag h]
    change _ = Vᴴ * M * V
    rw [← he]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have diag (i : Z) : ∑ o, w o * ((Vᴴ * A o * V) i i).re = h.eigenvalues i := by
    have eq := congrArg (fun B : Matrix Z Z ℂ => (B i i).re) hV
    simpa only [Matrix.sum_apply, Complex.re_sum, Matrix.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ref, Matrix.diagonal_apply_eq, Complex.ofReal_re] using eq
  intro f
  simp only [mul_sum, ← mul_assoc, id_eq]
  rw [sum_comm]
  simp only [← sum_mul, diag]

lemma chi_trace (A : O → Matrix Z Z ℂ) (w : O → ℝ) (M : Matrix Z Z ℂ)
    (h : M.IsHermitian) :
    let V : Matrix Z Z ℂ := h.eigenvectorUnitary
    chi w (fun o => (Vᴴ * A o * V)) id h.eigenvalues 1 =
      ∑ o, w o * ((A o)^2 * spectralInverse M h).trace.re := by
  intro V
  have hv : V * Vᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  refine sum_congr rfl fun o _ => ?_
  change _ = w o * ((A o)^2 * (V * pinv h.eigenvalues * Vᴴ)).trace.re
  rw [← spectral_trace _ _ _ hv, Matrix.trace, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, pinv, ref, Matrix.mul_diagonal, sq, Matrix.mul_apply,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, id_eq, one_mul,
    mul_comm]

end Spectral

section Uniform
variable {O I Z : Type*} [Fintype O] [Fintype I] [Fintype Z] [DecidableEq Z]

def uniform (_o : O) : ℝ := (Fintype.card O : ℝ)⁻¹

lemma uniform_nonneg (o : O) : 0 ≤ uniform o := by unfold uniform; positivity

lemma uniform_total (O : Type*) [Fintype O] [Nonempty O] : ∑ o : O, uniform o = 1 := by
  simp only [uniform, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

lemma avg_uw (f : O → ℝ) : ∑ o, uniform o * f o = avg f := by
  unfold uniform avg
  rw [← mul_sum, div_eq_mul_inv, mul_comm]

lemma avg_pair (f : O × I → ℝ) :
    avg f = avg (fun o => avg (fun i => f (o,i))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div,
    div_div, mul_comm (Fintype.card I : ℝ)]

omit [Fintype Z] [DecidableEq Z] in
lemma matrix_average (A : O → Matrix Z Z ℂ) (M : Matrix Z Z ℂ)
    (h : ∀ i j, cav (fun o => A o i j) = M i j) :
    ∑ o, (uniform o : ℂ) • A o = M := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, uniform, Complex.ofReal_inv,
    Complex.ofReal_natCast, ← mul_sum]
  rw [← h, cav, div_eq_mul_inv, mul_comm]

lemma cond_vn (A : O → Matrix Z Z ℂ) (ha : ∀ o, (A o).PosSemidef)
    (ht : ∀ o, (A o).trace = 1) :
    condEntropy uniform (fun o => (ha o).isHermitian.eigenvalues) =
      avg (fun o => vn (A o)) := by
  rw [← avg_uw]
  refine sum_congr rfl fun o _ => ?_
  simp only [total_eigs, ht, Complex.one_re, mul_one, div_one, vn_eq (ha o).isHermitian]

/-- A single Jensen inequality on the joint set of random labels and
spectral indices. The pseudoinverse here is the same matrix as in q14. -/
theorem collision_entropy [Nonempty O] (A : O → Matrix Z Z ℂ)
    (ha : ∀ o, (A o).PosSemidef) (ht : ∀ o, (A o).trace = 1)
    (M : Matrix Z Z ℂ) (h : M.IsHermitian) (hm : M.trace = 1)
    (he : ∀ i j, cav (fun o => A o i j) = M i j) {B : ℝ}
    (hc : avg (fun o => ((A o)^2 * spectralInverse M h).trace.re) ≤ B) :
    vn M - avg (fun o => vn (A o)) ≤ Real.log B := by
  let V : Matrix Z Z ℂ := h.eigenvectorUnitary
  have hb := rotated_blocks A ha V (Unitary.coe_mul_star_self _)
  have hd := rotated_marginal A uniform M (matrix_average A M he) h
  have hn : ∑ i, h.eigenvalues i = 1 := by rw [total_eigs, hm, Complex.one_re]
  have hp := QGapRetain.chi_pos hb hd hn uniform_nonneg zero_lt_one
  have hu := hb.entropy_bound hd hn uniform_nonneg (uniform_total _) zero_lt_one hp
  rw [Real.log_one, add_zero, cond_vn A ha ht, chi_trace, avg_uw] at hu
  rw [vn_eq h]
  rw [chi_trace, avg_uw] at hp
  exact hu.trans (Real.log_le_log hp hc)

end Uniform

section Q14
variable {N X E O P : Type*} [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X]
    [Fintype E] [DecidableEq E] [Nonempty E] [Fintype O] [DecidableEq O] [Fintype P]
    [DecidableEq P] {d : ℕ} [NeZero d]

abbrev Tables (N X : Type*) (d : ℕ) := (N → X → Key d) × (N × X → ZMod 4)

def eve (psi : (N → X) → Matrix E O ℂ) (F : (N → X) → Matrix (N → ZMod d) P ℂ)
    (r : Tables N X d) := environment (prepare psi F) r.1 r.2

def penalty (m d e s : ℝ) := s * Real.log e + Real.log (1 + m^2 * d^(-s))

omit [Nonempty E] [DecidableEq E] [DecidableEq O] [DecidableEq P] in
lemma marginal_trace
    (psi : (N → X) → Matrix E O ℂ)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (hf : ∑ a, hs (F a) = 1) :
    (marginal (prepare psi F)).trace = 1 := by
  rw [prepared_marginal, Matrix.trace_sum]
  simp [Matrix.trace_smul, hpsi, ← Complex.ofReal_sum, hf]

/-- Equation (36), environment side in natural units. All branches are
normalized before applying the entropy estimate. -/
theorem q14_eve (psi : (N → X) → Matrix E O ℂ)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (hf : ∑ a, hs (F a) = 1)
    (e : ℕ) (he : Fintype.card E = e ^ Fintype.card N) (he0 : 0 < (e : ℝ))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    vn (marginal (prepare psi F)) - avg (fun r => vn (eve psi F r)) ≤
      Fintype.card N * penalty (Fintype.card X) d e s := by
  let A := eve psi F
  let M := marginal (prepare psi F)
  have h := (marginal_pos (prepare psi F)).isHermitian
  have ha (r) : (A r).PosSemidef := posSemidef_self_mul_conjTranspose _
  have ht (r) : (A r).trace = 1 := prepared_trace psi hpsi F hf _ _
  have hm (i j) : cav (fun r => A r i j) = M i j := by
    rw [cav_prod_type]
    simp only [A, eve, environment_mean_entry, cav_const, M]
  have hc : avg (fun r => ((A r)^2 * spectralInverse M h).trace.re) ≤
      (e : ℝ) ^ (s * (Fintype.card N : ℝ)) *
      (1 + (Fintype.card X : ℝ) ^ 2 * (d : ℝ) ^ (-s)) ^ Fintype.card N := by
    rw [avg_pair]
    exact q14 psi hpsi F hf e he s hs0 hs1
  have hu := collision_entropy A ha ht M h (marginal_trace psi hpsi F hf) hm hc
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow he0, Real.log_pow] at hu
  unfold penalty
  exact hu.trans_eq (by ring)

#print axioms collision_entropy
#print axioms q14_eve
end Q14
end QGapCompiler
