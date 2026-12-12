import QGapCompilerFlags

/-!
# Entropy cost of recording an input-dependent sector

This file proves the general bound for any ensemble of subnormalized
positive matrices summing to a density matrix. No lower bound on an
eigenvalue or on a nonzero outcome probability is assumed.
-/
noncomputable section
open Matrix Finset QGapProjection QGapCollision QGapCompiler
open scoped ComplexConjugate ComplexOrder Kronecker
namespace QGapFee

variable {Z O : Type*} [Fintype Z] [DecidableEq Z]

omit [DecidableEq Z] [Fintype Z] in
lemma sum_pos (A : O → Matrix Z Z ℂ) (ha : ∀ o, (A o).PosSemidef) (s : Finset O) :
    (∑ o ∈ s, A o).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact PosSemidef.zero
  | @insert o s ho ih => rw [sum_insert ho]; exact (ha o).add ih

lemma factor (A : Matrix Z Z ℂ) (ha : A.PosSemidef) :
    ∃ B : Matrix Z Z ℂ, A = B * Bᴴ := by
  let U : Matrix Z Z ℂ := ha.isHermitian.eigenvectorUnitary
  let p := ha.isHermitian.eigenvalues
  let R := ref fun i => √(p i)
  have hR : R * Rᴴ = ref p := by
    rw [show Rᴴ = R from ref_adj _]
    unfold R ref
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha.eigenvalues_nonneg i)]
  refine ⟨U * R, ?_⟩
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U R, hR]
  exact ha.isHermitian.spectral_theorem

lemma collision_sub (A M : Matrix Z Z ℂ) (ha : A.PosSemidef) (hm : M.PosSemidef)
    (hb : (M-A).PosSemidef) :
    (A^2 * spectralInverse M hm.isHermitian).trace.re ≤ A.trace.re := by
  let V : Matrix Z Z ℂ := hm.isHermitian.eigenvectorUnitary
  let p := hm.isHermitian.eigenvalues
  have hv : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
  have ht : (Vᴴ * A * V).trace = A.trace := by
    rw [trace_mul_cycle, hv, Matrix.one_mul]
  change (A^2 * (V * pinv p * Vᴴ)).trace.re ≤ A.trace.re
  rw [← spectral_trace _ _ _ hv, ← ht]
  have hsub : (ref p - Vᴴ * A * V).PosSemidef := by
    rw [← spectral_diag hm.isHermitian]
    change (Vᴴ * M * V - Vᴴ * A * V).PosSemidef
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact hb.conjTranspose_mul_mul_same _
  obtain ⟨B,hB⟩ := factor _ (ha.conjTranspose_mul_mul_same V)
  rw [hB] at hsub ⊢
  have hc := white_contract p hm.eigenvalues_nonneg B hsub
  have hh := hs_contract _ B hc
  rw [Matrix.mul_assoc] at hh
  have he := hs_white_trace p hm.eigenvalues_nonneg (B * Bᴴ)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← sq] at he
  rwa [← he, Complex.ofReal_re, hs_trace_re]

variable [Fintype O] [DecidableEq O]

/-- A classical register with any number of outcomes costs at most
logarithm of the number of labels and cannot decrease entropy. -/
theorem label_cost (A : O → Matrix Z Z ℂ) (ha : ∀ o, (A o).PosSemidef)
    (ht : (∑ o, A o).trace = 1) :
    vn (∑ o, A o) ≤ ∑ o, vn (A o) ∧
      (∑ o, vn (A o)) ≤ vn (∑ o, A o) + Real.log (Fintype.card O) := by
  let M := ∑ o, A o
  have hm : M.PosSemidef := sum_pos A ha univ
  let V : Matrix Z Z ℂ := hm.isHermitian.eigenvectorUnitary
  let p := hm.isHermitian.eigenvalues
  let s := fun o => (ha o).isHermitian.eigenvalues
  let U := fun o => Vᴴ * ((ha o).isHermitian.eigenvectorUnitary : Matrix Z Z ℂ)
  let G := fun o => Vᴴ * A o * V
  let w : O → ℝ := fun _ => 1
  have hw (o : O) : 0 ≤ w o := zero_le_one
  have sumW : ∑ o, (w o : ℂ) • A o = M := by simp [w,M]
  have hp : ∑ i, p i = 1 := by
    rw [total_eigs, show M.trace = 1 from ht, Complex.one_re]
  have sumS : ∑ o, ∑ i, s o i = 1 := by
    simp only [s,total_eigs,← Complex.re_sum, ← Matrix.trace_sum,ht,Complex.one_re]
  have hB : Blocks (fun o => G o) s (fun o => U o) := rotated_blocks A ha V
    (Unitary.coe_mul_star_self _)
  have hr : Marginal w (fun o => G o) id p :=
    rotated_marginal A w M sumW hm.isHermitian
  have base : vn (∑ o, A o) = entropy p := vn_eq hm.isHermitian
  have out : ∑ o, vn (A o) = ∑ o, entropy (s o) :=
    sum_congr rfl fun o _ => vn_eq (ha o).isHermitian
  rw [base,out]
  constructor
  · have hχ : chi w (fun o => G o) id p 1 ≤ 1 := by
      rw [chi_trace A w M hm.isHermitian]
      apply le_trans _ sumS.le
      refine sum_le_sum fun o _ => ?_
      have hsub : (M - A o).PosSemidef := by
        unfold M
        rw [← sum_erase_add univ A (mem_univ o), add_sub_cancel_right]
        exact sum_pos A ha _
      rw [show w o = 1 from rfl,one_mul, total_eigs]
      exact collision_sub _ _ (ha o) hm hsub
    let b := atom w s (fun o => U o)
    have point (q : O × Z × Z) :
        b q * (Real.log (s q.1 q.2.1) - Real.log (p q.2.2)) ≤
             b q * ratio s id p 1 q - b q := by
      by_cases hb : b q = 0
      · simp [hb]
      obtain ⟨hs, hp'⟩ := hB.support hr hw q hb
      have he := Real.log_le_sub_one_of_pos (div_pos hs hp')
      rw [Real.log_div hs.ne' hp'.ne'] at he
      simpa only [ratio, id_eq, one_mul, mul_sub, mul_one] using
        mul_le_mul_of_nonneg_left he (show 0 ≤ b q from hB.atom_nonneg hw q)
    have h := sum_le_sum (s := univ) fun q _ => point q
    simp only [b, mul_sub, sum_sub_distrib,hB.total hr hp,← hB.chi_eq] at h
    have hpush := hB.push hr (fun i => Real.log (p i))
    simp only [id_eq] at hpush
    rw [hpush, hB.forget w (fun o i => Real.log (s o i))] at h
    simp only [w,one_mul] at h hχ
    simp only [entropy,sum_neg_distrib]
    linarith only [h,hχ]
  · have hcard : 0 < (Fintype.card O : ℝ) := by
      by_contra! h
      have hc : Fintype.card O = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero (by exact_mod_cast h)
      have : IsEmpty O := Fintype.card_eq_zero_iff.mp hc
      simp at sumS
    have hh := conditional_upper hB hr hw hm.eigenvalues_nonneg hp zero_lt_one hp
    rw [Real.log_one, add_zero] at hh
    have ht' : ∑ o, ((∑ i, s o i) * Real.log (∑ i, s o i)) ≥ -Real.log (Fintype.card O) := by
      let D := (Fintype.card O : ℝ)
      have one (o : O) : (∑ i, s o i) - D⁻¹ ≤
          (∑ i, s o i) * Real.log (∑ i, s o i) + (∑ i, s o i) * Real.log D := by
        let t := ∑ i, s o i
        have hn : 0 ≤ t := sum_nonneg fun _ _ => hB.nonneg o _
        change t - D⁻¹ ≤ t*Real.log t + t*Real.log D
        rcases hn.eq_or_lt with h|h
        · rw [← h]; simp [D]
        have hd : 0 < D := hcard
        have hx := xlogx_lower (mul_pos h hd).le
        rw [Real.log_mul h.ne' hd.ne'] at hx
        apply le_of_mul_le_mul_right _ hd
        rw [sub_mul, inv_mul_cancel₀ hd.ne']
        linarith only [hx]
      have hx := sum_le_sum (s := univ) fun o _ => one o
      rw [sum_sub_distrib,sum_add_distrib, ← sum_mul,sumS,one_mul,
        sum_const,card_univ,nsmul_eq_mul] at hx
      unfold D at hx
      rw [mul_inv_cancel₀ hcard.ne'] at hx
      linarith
    simp only [condEntropy,w,one_mul,entropy_rescale _ (hB.nonneg _),sum_add_distrib] at hh
    linarith only [hh,ht']

#print axioms label_cost
end QGapFee
