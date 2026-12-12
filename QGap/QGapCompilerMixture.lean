import QGapCompilerPerfect
import QGapPerfectWinter

/-! Elementary finite matrix estimates for the one-call hash. The
actual and ideal classical-quantum states have exactly the same
quantum marginal. Thus a single entropy-of-mixing penalty suffices. -/
noncomputable section
open Matrix Finset QGapProjection QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section Split
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

lemma split_spectrum (V : Matrix Z Z ℂ) (hV : Vᴴ * V = 1) (p : Z → ℝ) :
    ∃ P Q : Matrix Z Z ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
      V * ref p * Vᴴ = P - Q ∧
      P.trace + Q.trace = ((∑ i, |p i| : ℝ) : ℂ) := by
  let u := fun i => max (p i) 0
  let v := fun i => max (-p i) 0
  have hu : (ref u).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨le_max_right _ _,rfl⟩
  have hv : (ref v).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨le_max_right _ _,rfl⟩
  refine ⟨_,_,hu.mul_mul_conjTranspose_same V,hv.mul_mul_conjTranspose_same V,?_,?_⟩
  · have h : ref p = ref u - ref v := by
      rw [ref, ref, ref, diagonal_sub]
      simp only [← Complex.ofReal_sub, u, v, max_zero_sub_max_neg_zero_eq_self]
    rw [h, Matrix.mul_sub, Matrix.sub_mul]
  · rw [trace_mul_cycle, trace_mul_cycle V (ref v), hV, Matrix.one_mul, Matrix.one_mul,
      ref, ref, trace_diagonal, trace_diagonal, ← sum_add_distrib, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_add]
    rcases le_total 0 (p i) with h|h
    · simp [u,v,h,neg_nonpos.mpr h,abs_of_nonneg h]
    · simp [u,v,h,neg_nonneg.mpr h,abs_of_nonpos h]

lemma split_real (A : Matrix Z Z ℝ) (ha : A.IsHermitian) :
    ∃ P Q : Matrix Z Z ℂ, P.PosSemidef ∧ Q.PosSemidef ∧
      asComplex A = P - Q ∧ P.trace + Q.trace = (QGapHash.traceNorm ha : ℂ) := by
  let U : Matrix Z Z ℝ := ha.eigenvectorUnitary
  let V := asComplex U
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self ha.eigenvectorUnitary
  have hc : Vᴴ = asComplex Uᴴ := by
    ext i j
    simp only [V, Matrix.conjTranspose_apply, asComplex_apply, star_trivial, Complex.star_def,
      Complex.conj_ofReal]
  have hv : Vᴴ * V = 1 := by
    rw [hc]
    unfold V asComplex
    rw [← Matrix.map_mul, hu, Matrix.map_one _ (map_zero _) (map_one _)]
  have he : asComplex A = V * ref ha.eigenvalues * Vᴴ := by
    have h : A = U * diagonal ha.eigenvalues * Uᴴ := ha.spectral_theorem
    rw [hc]
    conv_lhs => rw [h]
    unfold V asComplex
    rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero Complex.ofRealHom)]
    rfl
  rw [he]
  exact split_spectrum V hv _

omit [Fintype Z] [DecidableEq Z] in
lemma psd_scale {A : Matrix Z Z ℂ} (ha : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c:ℂ) • A).PosSemidef := ha.smul (Complex.nonneg_iff.mpr ⟨hc,rfl⟩)

end Split

section Interpolate
variable {Z : Type*} [Fintype Z] [DecidableEq Z]
    {A B : Matrix Z Z ℂ} {α β : ℝ}

lemma concave_weighted {O : Type*} [Fintype O] (A : O → Matrix Z Z ℂ)
    (ha : ∀ o, (A o).PosSemidef) (ht : ∀ o, (A o).trace = 1)
    (w : O → ℝ) (hw : ∀ o, 0 ≤ w o) (hw' : ∑ o, w o = 1) :
    ∑ o, w o * vn (A o) ≤ vn (∑ o, (w o : ℂ) • A o) := by
  let M := ∑ o, (w o : ℂ) • A o
  have hm : M.PosSemidef := posSemidef_sum _ fun i _ => psd_scale (ha i) (hw i)
  have hm' : M.trace = 1 := by
    simp only [M, trace_sum, trace_smul, smul_eq_mul, ht, mul_one, ← Complex.ofReal_sum, hw',
      Complex.ofReal_one]
  let h := hm.isHermitian
  let V : Matrix Z Z ℂ := h.eigenvectorUnitary
  have hb := rotated_blocks A ha V (Unitary.coe_mul_star_self _)
  have hr := rotated_marginal A w M rfl h
  have hn : ∑ i, h.eigenvalues i = 1 := by rw [total_eigs, hm', Complex.one_re]
  have hu := conditional_upper hb hr hw hm.eigenvalues_nonneg hn zero_lt_one hn
  simp only [Real.log_one, add_zero, condEntropy, total_eigs, ht, Complex.one_re, mul_one,
    div_one] at hu
  rw [vn_eq h]
  refine le_trans (le_of_eq ?_) hu
  exact sum_congr rfl fun o _ => by rw [vn_eq (ha o).isHermitian]

lemma binary_bounds (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hta : A.trace = 1) (htb : B.trace = 1)
    (hα : 0 < α) (hβ : 0 < β) (h : α + β = 1) :
    let M := (α:ℂ) • A + (β:ℂ) • B
    α * vn A + β * vn B ≤ vn M ∧
      vn M ≤ α * vn A + β * vn B + Real.binEntropy β := by
  let G := fun b : Bool => if b then A else B
  let w := fun b : Bool => if b then α else β
  have hg (b) : (G b).PosSemidef := by cases b; exact hb; exact ha
  have ht (b) : (G b).trace = 1 := by cases b; exact htb; exact hta
  have hw (b) : 0 ≤ w b := by cases b; exact hβ.le; exact hα.le
  have hw' : ∑ b, w b = 1 := by simp [w,h]
  have hl := concave_weighted G hg ht w hw hw'
  let R := fun b => (w b : ℂ) • G b
  have hr (b) : (R b).PosSemidef := psd_scale (hg b) (hw b)
  have ht' : (∑ b, R b).trace = 1 := by
    simp only [R, trace_sum, trace_smul, smul_eq_mul, ht, mul_one, ← Complex.ofReal_sum, hw',
      Complex.ofReal_one]
  have hu := (QGapFee.label_cost R hr ht').1
  simp only [Fintype.sum_bool, G, R, w, ite_true, Bool.false_eq_true, ite_false] at hl hu
  rw [vn_scale _ ha hα, vn_scale _ hb hβ, hta, htb, Complex.one_re] at hu
  refine ⟨hl, hu.trans_eq ?_⟩
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1-β = α by linarith,
    Real.negMulLog_def]
  ring

/-- Common completion of two states. The signed entropy of the
correction pair is retained, avoiding an ambient dimension penalty. -/
theorem compare_mixed {P Q : Matrix Z Z ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hta : A.trace = 1) (htb : B.trace = 1) (htp : P.trace = 1) (htq : Q.trace = 1)
    {v : ℝ} (hv : 0 < v) (he : A + (v:ℂ) • Q = B + (v:ℂ) • P) :
    vn B - vn A ≤ v * (vn Q - vn P) + (1+v) * Real.binEntropy (v/(1+v)) := by
  let α := (1+v)⁻¹
  let β := v / (1+v)
  have hh : 0 < 1+v := by positivity
  have hα : 0 < α := inv_pos.mpr hh
  have hβ : 0 < β := div_pos hv hh
  have hs : α + β = 1 := by unfold α β; field_simp
  have h1 := (binary_bounds ha hq hta htq hα hβ hs).2
  have h2 := (binary_bounds hb hp htb htp hα hβ hs).1
  have hba : (β:ℂ) = (α:ℂ) * (v:ℂ) := by
    rw [← Complex.ofReal_mul]
    unfold α β
    rw [div_eq_inv_mul]
  have eq : (α:ℂ) • A + (β:ℂ) • Q = (α:ℂ) • B + (β:ℂ) • P := by
    rw [hba, mul_smul, mul_smul, ← smul_add, ← smul_add, he]
  rw [eq] at h1
  have h := mul_le_mul_of_nonneg_left (h2.trans h1) hh.le
  have hal : (1+v)*α = 1 := mul_inv_cancel₀ hh.ne'
  have hbe : (1+v)*β = v := mul_div_cancel₀ v hh.ne'
  simp only [mul_add (1+v), ← mul_assoc (1+v), hal, hbe, one_mul] at h
  change vn B - vn A ≤ v * (vn Q - vn P) + (1+v) * Real.binEntropy β
  linarith only [h]

#print axioms compare_mixed
#print axioms split_real
#print axioms binary_bounds
end Interpolate
end QGapCompiler
