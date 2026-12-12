import QGapCompilerMargin

/-! Correction by one distinguished diagonal block, followed by a
small strictly positive identity component and exact normalization. -/
noncomputable section
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler.Rational

variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]

def resolution (n d r : ℕ) := 4 * r * n * (1+d)

def base (M : Choi A B) (b : B) (r : ℕ) :=
  rounded M b (resolution (Fintype.card (A × B)) (Fintype.card B) r)

def scale (d r : ℕ) : ℝ := (1 + (r:ℝ)⁻¹ * d)⁻¹

def regular (M : Choi A B) (b : B) (r : ℕ) : Choi A B :=
  (scale (Fintype.card B) r : ℂ) • (base M b r + ((Complex.ofReal ((r:ℝ)⁻¹)) • (1 : Choi A B)))

lemma scale_pos (d r : ℕ) : 0 < scale d r := by unfold scale; positivity

lemma scale_le (d r : ℕ) : scale d r ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

omit [Nonempty A] [Nonempty B] in
lemma rational (M : Choi A B) (b : B) (r : ℕ) (i j : A × B) :
    Pair (regular M b r i j) := by
  have ht : Complex.ofReal ((r:ℝ)⁻¹) = (↑((r:ℚ)⁻¹) : ℂ) := by push_cast; rfl
  have hs : (scale (Fintype.card B) r : ℂ) =
      (((1+(r:ℚ)⁻¹ * Fintype.card B)⁻¹ : ℚ) : ℂ) := by
    unfold scale
    push_cast
    rfl
  rw [regular, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, hs, ht, smul_eq_mul,
    smul_eq_mul]
  apply Pair.scale
  refine Pair.add (rounded_pair _ _ _ _ _) (Pair.scale ?_ ((r:ℚ)⁻¹))
  rw [Matrix.one_apply]
  split
  · exact one
  · exact zero

omit [Nonempty A] [Nonempty B] [Fintype A] in
lemma part_one :
    part (1 : Choi A B) = (Fintype.card B : ℂ) • (1 : Square A) := by
  ext i j
  simp only [part, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
    sum_const, card_univ, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]

omit [Nonempty A] [Nonempty B] in
lemma regular_tp (M : Choi A B) (b : B) (r : ℕ) : part (regular M b r) = 1 := by
  rw [regular, part_scale, part_add, part_scale, part_one, base, rounded, repaired_tp, smul_smul]
  have hs : (scale (Fintype.card B) r : ℂ) =
      (1 + Complex.ofReal ((r:ℝ)⁻¹) * (Fintype.card B : ℂ))⁻¹ := by
    simp only [scale, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  have hn : (1 + Complex.ofReal ((r:ℝ)⁻¹) * (Fintype.card B : ℂ)) ≠ 0 := by
    have he := Complex.ofReal_ne_zero.mpr
      (show (1 + (r:ℝ)⁻¹ * Fintype.card B) ≠ 0 by positivity)
    simpa only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_natCast] using he
  rw [hs]
  conv_lhs => arg 2; arg 1; rw [← one_smul ℂ (1:Square A)]
  rw [← add_smul, inv_smul_smul₀ hn]

variable {M : Choi A B} {r : ℕ}

lemma base_error (hm : Channel M) (b : B) (hr : 0 < r) (i j : A × B) :
    ‖base M b r i j - M i j‖ ≤ (r:ℝ)⁻¹ / (2 * Fintype.card (A × B)) := by
  have hN : 0 < resolution (Fintype.card (A × B)) (Fintype.card B) r := by
    unfold resolution
    positivity
  refine (rounded_bound hm b hN i j).trans_eq ?_
  unfold resolution
  push_cast
  field_simp
  norm_num

lemma regular_pd (hm : Channel M) (b : B) (hr : 0 < r) : (regular M b r).PosDef := by
  let t := (r:ℝ)⁻¹
  let n := (Fintype.card (A × B):ℝ)
  have hn : 0 < n := by unfold n; positivity
  have ht : 0 < t := by unfold t; positivity
  have he : (base M b r - M).IsHermitian :=
    (rounded_adj hm.positive.isHermitian b _).sub hm.positive.isHermitian
  have hp := margin he (show 0 ≤ t / (2*n) by positivity)
    (base_error hm b hr) (show n * (t / (2*n)) < t by field_simp; linarith)
  have h : (base M b r + (t:ℂ) • (1 : Choi A B)).PosDef := by
    have hx := hp.add_posSemidef hm.positive
    rw [add_right_comm, sub_add_cancel] at hx
    exact hx
  exact h.smul (show (0:ℂ) < (scale (Fintype.card B) r:ℂ) from
    Complex.pos_iff.mpr ⟨scale_pos _ _,rfl⟩)

theorem regular_channel (hm : Channel M) (b : B) (hr : 0 < r) : Channel (regular M b r) := by
  refine ⟨(regular_pd hm b hr).posSemidef,?_⟩
  intro i j
  change part (regular M b r) i j = _
  rw [regular_tp, Matrix.one_apply]

lemma bounded (hm : Channel M) (b : B) (hr : 0 < r) (i j : A × B) :
    ‖M i j - regular M b r i j‖ ≤
      (2 + (Fintype.card (A × B):ℝ)) * (r:ℝ)⁻¹ := by
  let n := (Fintype.card (A × B) : ℝ)
  let d := (Fintype.card B : ℝ)
  let t := (r:ℝ)⁻¹
  let s := scale (Fintype.card B) r
  have hs : 0 < s := scale_pos _ _
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 < d := by unfold d; positivity
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos (α := A × B)
  have h1 : ‖base M b r i j - M i j‖ ≤ t := by
    refine (base_error hm b hr i j).trans ?_
    exact div_le_self ht.le (by change 1 ≤ 2*n; linarith)
  have h2 : ‖(t:ℂ) * (1:Choi A B) i j‖ ≤ t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    refine mul_le_of_le_one_right ht.le ?_
    rw [Matrix.one_apply]
    split <;> simp
  have h3 : ‖(t:ℂ) * d * M i j‖ ≤ n*t := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left (entry_bound hm.positive i j)
      (mul_pos ht hd).le).trans_eq ?_
    rw [channel_trace hm, Complex.natCast_re]
    unfold n d
    rw [Fintype.card_prod, Nat.cast_mul]
    ring
  have hid : (s:ℂ) * (1 + (t:ℂ) * d) = 1 := by
    rw [← Complex.ofReal_mul t, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    have he : s * (1 + t*d) = 1 := inv_mul_cancel₀ (by positivity)
    rw [he,Complex.ofReal_one]
  have he : regular M b r i j - M i j = (s:ℂ) *
      (base M b r i j - M i j + (t:ℂ) * (1:Choi A B) i j - (t:ℂ) * d * M i j) := by
    rw [regular, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
    change (s:ℂ) * (base M b r i j + t * (1:Choi A B) i j) - M i j = _
    linear_combination M i j * hid
  rw [norm_sub_rev, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (scale_le _ _)).trans ?_
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    h3).trans_eq ?_)
  change t + t + n*t = (2+n)*t
  ring

theorem regular_error (hm : Channel M) (b : B) (hr : 0 < r) :
    distance hm (regular_channel hm b hr) ≤
      (Fintype.card (A × B):ℝ)^2 * ((2 + (Fintype.card (A × B):ℝ)) * (r:ℝ)⁻¹) :=
  trace_bound _ (by positivity) (bounded hm b hr)

#print axioms regular_error
#print axioms regular_channel
#print axioms rational
end QGapCompiler.Rational
