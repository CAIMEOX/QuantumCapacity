import QCCutAnalysisDefs
import QuantumCapacity.Computability.RatCode

/-! Every test can use one full reference-input vector. Strict tests of the
finite polynomials persist when its coordinates are made rational. -/
noncomputable section
open Matrix Finset QGapCompiler
open scoped ComplexConjugate ComplexOrder Topology
namespace QuantumCapacity.QCut

section Normalization
variable {I : Type} [Fintype I]

lemma pureM_valid (u : I → ℂ) (hu : 0 < mass u) :
    Density (pureM u) ∧ Pure (pureM u) := by
  let v : I → ℂ := fun i => u i / (Real.sqrt (mass u) : ℂ)
  have he (i j : I) : pureM u i j = v i * star (v j) := by
    simp only [pureM, of_apply, v, Complex.star_def, map_div₀, Complex.conj_ofReal,
      div_mul_div_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hu.le]
  have hp : pureM u = vecMulVec v (star v) := by
    ext i j
    exact he i j
  refine ⟨⟨hp.symm ▸ posSemidef_vecMulVec_self_star v, ?_⟩,v,he⟩
  have hsum : (∑ i, u i * star (u i)) = (mass u : ℂ) := by
    simp only [mass, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_sum]
  simp only [Matrix.trace, diag_apply, pureM, of_apply, ← sum_div, hsum]
  exact div_self (Complex.ofReal_ne_zero.mpr hu.ne')

lemma exists_vector (M : Tests I) : ∃ u : I → ℂ, 0 < mass u ∧ pureM u = M.val := by
  obtain ⟨u, hu⟩ := M.property.2
  have hm : mass u = 1 := by
    have ht := congrArg Complex.re M.property.1.total
    simpa only [mass, Matrix.trace, diag_apply, hu, Complex.re_sum, Complex.one_re] using ht
  refine ⟨u, hm.symm ▸ zero_lt_one, ?_⟩
  ext i j
  simp only [pureM, of_apply, hm, Complex.ofReal_one, div_one, hu]

lemma continuous_mass : Continuous (mass (I := I)) := by
  exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp
    ((continuous_apply i).mul (continuous_apply i).star)

lemma continuousAt_pureM (u : I → ℂ) (hu : 0 < mass u) :
    ContinuousAt pureM u := by
  let V : (I → ℂ) → Square I := fun w => Matrix.of fun i j => w i * star (w j)
  have hc : Continuous V := continuous_matrix fun i j =>
    (continuous_apply i).mul (continuous_apply j).star
  have he : pureM (I := I) = fun w => (mass w : ℂ)⁻¹ • V w := by
    funext w
    ext i j
    simp only [pureM, V, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [he]
  exact ((Complex.continuous_ofReal.comp continuous_mass).continuousAt.inv₀
    (Complex.ofReal_ne_zero.mpr hu.ne')).smul hc.continuousAt

end Normalization

section FinitePolynomials
variable {I R A B : Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype A]

lemma continuous_entropy (m : ℕ) : Continuous (entropy (I := I) m) := by
  apply continuous_finsetSum
  intro i _
  have hp : Continuous (fun M : Square I => M * (1 - M)^(i+1)) :=
    continuous_id.mul ((continuous_const.sub continuous_id).pow _)
  exact (Complex.continuous_re.comp hp.matrix_trace).div_const _

omit [Fintype A] in
lemma continuous_discard : Continuous (discard (R := R) (A := A)) := by
  exact continuous_matrix fun i j => continuous_finsetSum _ fun r _ =>
    continuous_id.matrix_elem (r,i.2) (r,j.2)

omit [Fintype R] in
lemma continuous_act (J : Choi A B) : Continuous (act (R := R) J) := by
  exact continuous_matrix fun i j => continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun l _ =>
      (continuous_id.matrix_elem (i.1,k) (j.1,l)).mul continuous_const

lemma continuousAt_score (x : ChoiCode) (n m : ℕ) (u : Ix x n → ℂ) (hu : 0 < mass u) :
    ContinuousAt (score x n m) u := by
  have hw := (continuous_act (R := Fin n → x.In)
    (stack (fun _ : Fin n => x.matrix))).continuousAt.comp (continuousAt_pureM u hu)
  exact ((continuous_entropy m).continuousAt.comp (continuous_discard.continuousAt.comp hw)).sub
    ((continuous_entropy m).continuousAt.comp hw)

end FinitePolynomials

section RationalCoordinates

private lemma dense_fraction : DenseRange Fraction.value := by
  choose f hf using Effective.RatCode.value_surj
  have he : Fraction.value ∘ f = (Rat.cast : ℚ → ℝ) := by
    funext q
    refine Eq.trans ?_ (congrArg (Rat.cast : ℚ → ℝ) (hf q))
    simp only [Function.comp_apply, Effective.RatCode.value, Fraction.value, Rat.cast_div, Rat.cast_sub,
      Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  exact DenseRange.of_comp (g := f) (he.symm ▸ Rat.denseRange_cast)

lemma dense_decode : DenseRange decode := by
  let mkC : ℝ × ℝ → ℂ := fun z => (z.1 : ℂ) + z.2 * Complex.I
  have hs : Function.Surjective mkC := fun z => ⟨(z.re,z.im),z.re_add_im⟩
  have hc : Continuous mkC :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact hs.denseRange.comp (dense_fraction.prodMap dense_fraction) hc

variable {I : Type} [Fintype I] [Nonempty I]

lemma list_coordinates (idx : I → ℕ) (hi : Function.Injective idx)
    (w : I → Fraction × Fraction) :
    ∃ v : List (Fraction × Fraction), amplitudes v idx = fun i => decode (w i) := by
  let bound := univ.sup idx + 1
  let f : Fin bound → Fraction × Fraction := fun j => w (Function.invFun idx j.val)
  refine ⟨List.ofFn f, ?_⟩
  funext i
  have hlen : idx i < (List.ofFn f).length := by
    rw [List.length_ofFn]
    exact Nat.lt_succ_of_le (Finset.le_sup (mem_univ i))
  rw [amplitudes, List.getD, List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn]
  exact congrArg (fun j => decode (w j)) (Function.leftInverse_invFun hi i)

lemma strict_rational (idx : I → ℕ) (hi : Function.Injective idx)
    {f : (I → ℂ) → ℝ} {u : I → ℂ} {b : ℝ} (hf : ContinuousAt f u)
    (hu : 0 < mass u) (hb : b < f u) :
    ∃ v : List (Fraction × Fraction),
      0 < mass (amplitudes v idx) ∧ b < f (amplitudes v idx) := by
  have hd : DenseRange (fun w : I → Fraction × Fraction => fun i => decode (w i)) :=
    DenseRange.piMap (f := fun _ : I => decode) (fun _ => dense_decode)
  have hh : {w | 0 < mass w ∧ b < f w} ∈ 𝓝 u :=
    (Filter.Tendsto.eventually_const_lt hu continuous_mass.continuousAt).and
      (Filter.Tendsto.eventually_const_lt hb hf)
  obtain ⟨w,hw⟩ := hd.mem_nhds hh
  obtain ⟨v,hv⟩ := list_coordinates idx hi w
  exact ⟨v,by rw [hv]; exact hw⟩

end RationalCoordinates

#print axioms pureM_valid
#print axioms continuousAt_score
#print axioms strict_rational
end QuantumCapacity.QCut
end
