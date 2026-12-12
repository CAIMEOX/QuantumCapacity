import QGapCompilerEqual

/-! Quantum conditional entropy range and the one-site continuity
estimate of Q19. The spectator marginals coincide exactly. The proof
does not need strong subadditivity. All inequalities here use nats. -/
noncomputable section
open Matrix Finset QGapProjection
open scoped ComplexConjugate ComplexOrder Kronecker
namespace QGapCompiler

section Partial
variable {R S : Type*} [Fintype R] [Fintype S]

def part (A : Matrix (R × S) (R × S) ℂ) : Matrix R R ℂ :=
  Matrix.of fun i j => ∑ s, A (i,s) (j,s)

lemma part_trace (A : Matrix (R × S) (R × S) ℂ) : (part A).trace = A.trace := by
  simp only [part, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fintype.sum_prod_type]

omit [Fintype R] in
lemma part_pos {A : Matrix (R × S) (R × S) ℂ} (ha : A.PosSemidef) :
    (part A).PosSemidef := by
  have h : part A = ∑ s : S, A.submatrix (fun i => (i,s)) (fun i => (i,s)) := by
    ext i j
    simp only [part, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [h]
  exact posSemidef_sum _ fun _ _ => ha.submatrix _

omit [Fintype R] in
lemma part_sub (A B : Matrix (R × S) (R × S) ℂ) :
    part (A - B) = part A - part B := by
  ext i j
  simp only [part, Matrix.of_apply, Matrix.sub_apply, sum_sub_distrib]

omit [Fintype R] in
lemma part_add (A B : Matrix (R × S) (R × S) ℂ) :
    part (A + B) = part A + part B := by
  ext i j
  simp only [part, Matrix.of_apply, Matrix.add_apply, sum_add_distrib]

omit [Fintype R] in
lemma part_scale (c : ℂ) (A : Matrix (R × S) (R × S) ℂ) :
    part (c • A) = c • part A := by
  ext i j
  simp only [part, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]

lemma part_sandwich {T : Type*} [DecidableEq S] (A : Matrix (R × S) (R × S) ℂ)
    (V : Matrix T R ℂ) :
    part ((V ⊗ₖ (1 : Matrix S S ℂ)) * A * (V ⊗ₖ 1)ᴴ) = V * part A * Vᴴ := by
  ext i j
  simp only [part, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, apply_ite star, star_zero]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Partial

section Range
variable {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Nonempty S]
    {A : Matrix (R × S) (R × S) ℂ}

lemma entropy_upper (ha : A.PosSemidef) (ht : A.trace = 1) :
    vn A ≤ vn (part A) + Real.log (Fintype.card S) := by
  have hp := part_pos ha
  let p := hp.isHermitian.eigenvalues
  let V : Matrix R R ℂ := hp.isHermitian.eigenvectorUnitary
  let U := V ⊗ₖ (1 : Matrix S S ℂ)
  have hv : V * Vᴴ = 1 := Unitary.coe_mul_star_self hp.isHermitian.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := by
    unfold U
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      hv, Matrix.one_mul, Matrix.one_kronecker_one]
  have he : part (Uᴴ * A * U) = QGapCollision.ref p := by
    rw [show Uᴴ * A * U = Uᴴ * A * Uᴴᴴ by rw [conjTranspose_conjTranspose]]
    unfold U
    rw [conjTranspose_kronecker, conjTranspose_one, part_sandwich, conjTranspose_conjTranspose]
    exact QGapCollision.spectral_diag hp.isHermitian
  have hb := rotated_blocks (fun _ : Unit => A) (fun _ => ha) U hu
  have hm : Marginal (fun _ : Unit => 1) (fun _ => Uᴴ * A * U) Prod.fst p := by
    intro f
    simp only [Fintype.sum_unique, one_mul, Fintype.sum_prod_type, ← sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.re_sum]
    change (part (Uᴴ * A * U) i i).re * _ = _
    rw [he, QGapCollision.ref, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have htp : ∑ i, p i = 1 :=
    (total_eigs _).trans (by rw [part_trace, ht, Complex.one_re])
  have hd : ∑ x : R × S, p x.1 = (Fintype.card S : ℝ) := by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, htp,
      mul_one]
  have h := conditional_upper hb hm (fun _ => zero_le_one) hp.eigenvalues_nonneg htp
    (by positivity) hd
  simp only [condEntropy, total_eigs, ht, Complex.one_re, one_mul, div_one,
    Fintype.sum_unique] at h
  rw [vn_eq ha.isHermitian, vn_eq hp.isHermitian]
  exact h

lemma entropy_lower (ha : A.PosSemidef) (ht : A.trace = 1) :
    vn (part A) ≤ vn A + Real.log (Fintype.card S) := by
  obtain ⟨G,he⟩ := QGapFee.factor A ha
  let H : Matrix ((R × S) × S) R ℂ :=
    Matrix.of fun i j => star (G (j,i.2) i.1)
  have hh : Hᴴ * H = part A := by
    ext i j
    simp only [he, part, H, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, star_star]
    conv_lhs => enter [2,k]; rw [sum_comm]
    rw [sum_comm]
  have hp : part (H * Hᴴ) = Gᴴ * G := by
    ext i j
    simp only [part, H, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, star_star]
    rw [sum_comm]
  have ht' : (H * Hᴴ).trace = 1 := by rw [trace_mul_comm, hh, part_trace, ht]
  have h := entropy_upper (posSemidef_self_mul_conjTranspose H) ht'
  rw [hp, QGapFee.vn_swap H Hᴴ (gram_hermitian _) (posSemidef_conjTranspose_mul_self _).isHermitian,
    hh, QGapFee.vn_swap Gᴴ G (posSemidef_conjTranspose_mul_self _).isHermitian
      (gram_hermitian _), ← he] at h
  exact h

lemma correction_range {B : Matrix (R × S) (R × S) ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hta : A.trace = 1) (htb : B.trace = 1) (h : part A = part B) :
    vn A - vn B ≤ 2 * Real.log (Fintype.card S) := by
  have h1 := entropy_upper ha hta
  rw [h] at h1
  linarith only [h1, entropy_lower hb htb]

#print axioms entropy_upper
#print axioms entropy_lower
section Continuity
variable {B P Q : Matrix (R × S) (R × S) ℂ} {v : ℝ}

def localLoss (d v : ℝ) := 2*v * Real.log d + (1+v) * Real.binEntropy (v/(1+v))

/-- If the original states and the two signed corrections agree
after discarding the changing subsystem, only its dimension enters. -/
theorem local_continuity
    (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hta : A.trace = 1) (htb : B.trace = 1)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (he : A-B = P-Q)
    (hr : part A = part B) (hv : 0 < v) (ht : P.trace.re ≤ v) :
    |vn B - vn A| ≤ localLoss (Fintype.card S) v := by
  have hs : part P = part Q := by
    have h := congrArg part he
    rw [part_sub, part_sub, hr, sub_self] at h
    exact sub_eq_zero.mp h.symm
  have ht' : P.trace = Q.trace := by rw [← part_trace,hs,part_trace]
  let t := P.trace.re
  let C := ((v-t:ℝ):ℂ) • A
  have hc : C.PosSemidef := psd_scale ha (sub_nonneg.mpr ht)
  let U := (v:ℂ)⁻¹ • (P+C)
  let V := (v:ℂ)⁻¹ • (Q+C)
  have hu : U.PosSemidef := by
    unfold U
    rw [← Complex.ofReal_inv]
    exact psd_scale (hp.add hc) (by positivity)
  have hw : V.PosSemidef := by
    unfold V
    rw [← Complex.ofReal_inv]
    exact psd_scale (hq.add hc) (by positivity)
  have htP : P.trace = (t:ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  have htU : U.trace = 1 := by
    unfold U C
    rw [trace_smul, trace_add, trace_smul, smul_eq_mul, smul_eq_mul, hta, mul_one,
      Complex.ofReal_sub, htP, add_sub_cancel, inv_mul_cancel₀ (by positivity)]
  have htV : V.trace = 1 := by
    unfold V
    rw [trace_smul, trace_add, ← ht', ← trace_add, ← trace_smul]
    exact htU
  have hUV : part U = part V := by
    unfold U V
    rw [part_scale, part_scale, part_add, part_add, hs]
  have eq : A + (v:ℂ) • V = B + (v:ℂ) • U := by
    unfold V U
    rw [smul_inv_smul₀ (by positivity : (v:ℂ) ≠ 0),
      smul_inv_smul₀ (by positivity : (v:ℂ) ≠ 0), ← add_assoc, ← add_assoc]
    rw [add_comm B P, sub_eq_sub_iff_add_eq_add.mp he]
  have h1 := compare_mixed ha hb hu hw hta htb htU htV hv eq
  have h2 := compare_mixed hb ha hw hu htb hta htV htU hv eq.symm
  have h3 := mul_le_mul_of_nonneg_left (correction_range hu hw htU htV hUV) hv.le
  have h4 := mul_le_mul_of_nonneg_left (correction_range hw hu htV htU hUV.symm) hv.le
  unfold localLoss
  exact abs_le.mpr ⟨by linarith only [h2,h3],by linarith only [h1,h4]⟩

#print axioms local_continuity
end Continuity
end Range
end QGapCompiler
