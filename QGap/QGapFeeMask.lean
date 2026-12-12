import QGapFee

/-!
# A flagged maximally mixed register for a sum of letter prices

Arbitrary dependence between the letters is permitted. The other system
can be any quantum ensemble, including noncommuting states. Conditioned
on a letter, use a Bernoulli sector bit. In the active sector the extra
register is uniformly random on 2^M points, and otherwise it is fixed.
We keep the coarse and fine labels separately, allowing zero blocks.
-/
open Matrix Finset QGapCompiler QGapProjection
open scoped ComplexOrder Kronecker
noncomputable section
namespace QGapFee

section Coin

variable {I : Type*} [Fintype I] [DecidableEq I]

def coin (q : ℝ) (b : Bool) := if b then q else 1-q
def law (z : I → ℝ) (b : I → Bool) := ∏ i, coin (z i) (b i)
def count (b : I → Bool) : ℝ := ∑ i, if b i then (1 : ℝ) else 0

lemma total (z : I → ℝ) : ∑ b, law z b = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : I => Bool) (fun i => coin (z i))
  unfold law
  rw [← h]
  simp [coin]
  
lemma first (z : I → ℝ) (i : I) :
    ∑ b, law z b * (if b i then 1 else 0) = z i := by
  let f := fun j : I => fun b : Bool =>
    coin (z j) b * (if j = i then (if b then 1 else 0) else 1)
  have hp (b : I → Bool) :
      law z b * (if b i then 1 else 0) = ∏ j, f j (b j) := by
    unfold f law
    rw [prod_mul_distrib]
    simp
  simp_rw [hp]
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) f]
  have h (j : I) : ∑ b, f j b = if j = i then z j else 1 := by
    by_cases hj : j = i <;> simp [f,coin,hj]
  simp_rw [h]
  simp

lemma active_mean (z : I → ℝ) :
    ∑ b, law z b * count b = ∑ i, z i := by
  simp only [count, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => first z i

omit [DecidableEq I] in
lemma law_nonneg (z : I → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (b : I → Bool) :
    0 ≤ law z b := by
  apply prod_nonneg
  intro i _
  unfold coin
  split
  · exact (hz i).1
  · exact sub_nonneg.mpr (hz i).2

/-- A register with M bits, padded also on inactive sites. -/
abbrev Fine (M : ℕ) := Fin (2^M)
def inside (M : ℕ) (b : Bool) (t : Fine M) : ℝ :=
  if b then (2^M:ℝ)⁻¹ else if t.val = 0 then 1 else 0

def withinLaw (M : ℕ) (b : I → Bool) (t : I → Fine M) :=
  ∏ i, inside M (b i) (t i)

lemma inside_total (M : ℕ) (b : Bool) : ∑ t, inside M b t = 1 := by
  cases b
  · have h (i : Fine M) : i.val = 0 ↔ i = ⟨0,by positivity⟩ := by
      exact ⟨fun he => Fin.ext he, by rintro rfl; rfl⟩
    simp [inside,h]
  · simp only [inside,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)

omit [DecidableEq I] in
lemma within_nonneg (M : ℕ) (b : I → Bool) (t : I → Fine M) :
    0 ≤ withinLaw M b t := by
  apply prod_nonneg
  intro i _
  unfold inside
  split_ifs <;> positivity

lemma within_total (M : ℕ) (b : I → Bool) : ∑ t, withinLaw M b t = 1 := by
  unfold withinLaw
  rw [← Fintype.prod_sum (κ := fun _ : I => Fine M) (fun i => inside M (b i))]
  simp [inside_total]

omit [DecidableEq I] in
lemma within_log (M : ℕ) (b : I → Bool) (t : I → Fine M) (h : withinLaw M b t ≠ 0) :
    Real.log (withinLaw M b t) = -count b * M * Real.log 2 := by
  unfold withinLaw at h ⊢
  have hh := Finset.prod_ne_zero_iff.mp h
  rw [Real.log_prod hh,count,← sum_neg_distrib,sum_mul,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hx := hh i hi
  unfold inside at hx ⊢
  split_ifs <;> simp_all [Real.log_inv, Real.log_pow]

end Coin

section Sector
variable {Ω I Z : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype Z] [DecidableEq Z]

def mix (A : Ω → Matrix Z Z ℂ) (z : Ω → I → ℝ) (b : I → Bool) :=
  ∑ x, (law (z x) b : ℂ) • A x

def output (A : Ω → Matrix Z Z ℂ) (z : Ω → I → ℝ) (M : ℕ) :=
  blockDiagonal fun u : (I → Bool) × (I → Fine M) =>
    (withinLaw M u.1 u.2 : ℂ) • mix A z u.1

omit [DecidableEq Z] [Fintype Z] [DecidableEq I] in
lemma mix_pos (A : Ω → Matrix Z Z ℂ) (z : Ω → I → ℝ)
    (ha : ∀ x, (A x).PosSemidef) (hz : ∀ x i, z x i ∈ Set.Icc 0 1) (b : I → Bool) :
    (mix A z b).PosSemidef := by
  refine sum_pos _ (fun x => (ha x).smul ?_) _
  exact Complex.nonneg_iff.mpr ⟨law_nonneg _ (hz x) _,rfl⟩

omit [DecidableEq Z] [Fintype Z] in
lemma collapse (A : Ω → Matrix Z Z ℂ) (z : Ω → I → ℝ) :
    ∑ b, mix A z b = ∑ x, A x := by
  unfold mix
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_smul,← Complex.ofReal_sum,total,Complex.ofReal_one,one_smul]

omit [DecidableEq Z] in
lemma trace_mean (A : Ω → Matrix Z Z ℂ) (z : Ω → I → ℝ) :
    ∑ b, (mix A z b).trace.re * count b =
       ∑ x, (A x).trace.re * ∑ i, z x i := by
  simp only [mix, Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul,
     smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
     zero_mul,sub_zero,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← active_mean (z x), mul_sum]
  exact sum_congr rfl fun b _ => by ring

lemma vn_zero (Z : Type*) [Fintype Z] [DecidableEq Z] :
    vn (0 : Matrix Z Z ℂ) = 0 := by
  have h := vn_scale (0 : Matrix Z Z ℂ) PosSemidef.zero
    (show 0 < (2:ℝ) by norm_num)
  rw [smul_zero, trace_zero, Complex.zero_re] at h
  linarith

lemma one_sector (M : ℕ) (b : I → Bool) (G : Matrix Z Z ℂ) (hg : G.PosSemidef) :
    ∑ r, vn ((withinLaw M b r : ℂ) • G) =
      vn G + G.trace.re * count b * M * Real.log 2 := by
  have point (r : I → Fine M) :
      vn ((withinLaw M b r : ℂ) • G) = withinLaw M b r *
          (vn G + G.trace.re * count b * M * Real.log 2) := by
    rcases (within_nonneg M b r).eq_or_lt with h|h
    · rw [← h,Complex.ofReal_zero,zero_smul,zero_mul,vn_zero]
    rw [vn_scale G hg h, within_log _ _ _ h.ne']
    ring
  simp_rw [point]
  rw [← sum_mul,within_total,one_mul]

omit [DecidableEq I] [Fintype Z] [DecidableEq Z] in
/-- The charge operator is a product of independently prepared letter
states conditional on the input. It reveals only the coarse mask and a
conditionally uniform register. -/
theorem output_formula (A : Ω → Matrix Z Z ℂ) (z : Ω → I → ℝ) (M : ℕ) :
    output A z M =
      ∑ x, A x ⊗ₖ diagonal (fun u : (I → Bool) × (I → Fine M) =>
        ((∏ i, coin (z x i) (u.1 i) * inside M (u.1 i) (u.2 i) : ℝ) : ℂ)) := by
  ext u v
  simp only [output, blockDiagonal_apply, mix, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : u.2 = v.2
  · simp only [h, ite_true, mul_sum, prod_mul_distrib,law,withinLaw,Complex.ofReal_mul]
    exact sum_congr rfl fun x _ => by ring
  simp [h]

theorem charged_entropy (A : Ω → Matrix Z Z ℂ) (z : Ω → I → ℝ) (M : ℕ)
    (ha : ∀ x, (A x).PosSemidef) (hz : ∀ x i, z x i ∈ Set.Icc 0 1) :
    vn (output A z M) = (∑ b, vn (mix A z b)) +
      (∑ x, (A x).trace.re * ∑ i, z x i)*M*Real.log 2 := by
  have pos (u : (I → Bool) × (I → Fine M)) :
      ((withinLaw M u.1 u.2 : ℂ) • mix A z u.1).PosSemidef :=
    (mix_pos A z ha hz u.1).smul (Complex.nonneg_iff.mpr ⟨within_nonneg _ _ _,rfl⟩)
  rw [output,vn_blocks _ pos,Fintype.sum_prod_type]
  simp only [one_sector M _ _ (mix_pos A z ha hz _), sum_add_distrib, ← sum_mul, trace_mean]

theorem fee_bits (A : Ω → Matrix Z Z ℂ) (z : Ω → I → ℝ) (M : ℕ)
    (ha : ∀ x, (A x).PosSemidef) (ht : (∑ x, A x).trace = 1)
    (hz : ∀ x i, z x i ∈ Set.Icc 0 1) :
    let f := (∑ x, (A x).trace.re * ∑ i, z x i) * M
    let cost := (vn (output A z M) - vn (∑ x, A x))/Real.log 2
    f ≤ cost ∧ cost ≤ f + Fintype.card I := by
  have hc := label_cost (mix A z) (mix_pos A z ha hz) (by rw [collapse]; exact ht)
  rw [collapse,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hc
  dsimp only
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [charged_entropy A z M ha hz, le_div_iff₀ hl, div_le_iff₀ hl]
  constructor <;> linarith only [hc.1,hc.2]

end Sector
#print axioms output_formula
#print axioms fee_bits
end QGapFee
