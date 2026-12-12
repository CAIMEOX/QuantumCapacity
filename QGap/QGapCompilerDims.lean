import QGapCompilerAll

/-! A purely integral choice of dimensions for any requested inverse
precision r. Neither the choice nor the offset depends on a witness,
on the block length, or on the entries of an optimal input. -/
noncomputable section
namespace QGapCompiler

def width (m e h r : ℕ) := 2 + 2 * r * (2 * e + m^2 + h + 1)
def dimZ (q : ℕ) := 2 ^ (q * q)
def dimY (q L : ℕ) := 2 ^ (q * (L*q))
def offset (q L : ℕ) := q*q + q*(L*q)

lemma width_two (m e h r : ℕ) : 2 ≤ width m e h r := Nat.le_add_right _ _

lemma log2_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

lemma bits_pow (k : ℕ) : bits (Real.log ((2^k : ℕ) : ℝ)) = k := by
  rw [bits, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

lemma integer_offset (q L : ℕ) :
    bits (Real.log (dimZ q)) + bits (Real.log (dimY q L)) = offset q L := by
  rw [dimZ, dimY, bits_pow, bits_pow, offset, Nat.cast_add]

lemma power_decay {q k : ℕ} (hq : 0 < q) (hk : 0 < k) :
    (((2^(q*k) : ℕ) : ℝ) ^ (-(q : ℝ)⁻¹)) ≤ (k : ℝ)⁻¹ := by
  have hx : (q : ℝ) ≠ 0 := by positivity
  have h : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by positivity),
    ← Real.rpow_natCast_mul (by positivity), Nat.cast_mul, mul_comm (q : ℝ),
    mul_assoc, mul_inv_cancel₀ hx, mul_one, Real.rpow_natCast]
  exact inv_anti₀ (by positivity) h

lemma log_add_one {x : ℝ} (h : 0 ≤ x) : Real.log (1+x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)]

lemma bound_penalty {q e : ℕ} (hq : 0 < q) (he : 0 < e) (m : ℕ) :
    penalty m (dimZ q) e (q : ℝ)⁻¹ ≤ ((e:ℝ) + (m:ℝ)^2) / q := by
  have h : Real.log e ≤ e := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < e by positivity)]
  have hx := mul_le_mul_of_nonneg_right h (show 0 ≤ (q:ℝ)⁻¹ by positivity)
  have hy := mul_le_mul_of_nonneg_left (power_decay hq hq) (sq_nonneg (m:ℝ))
  unfold penalty dimZ
  refine (add_le_add (show (q : ℝ)⁻¹ * Real.log e ≤ (e:ℝ) * (q:ℝ)⁻¹ by
    rw [mul_comm]; exact hx) ((log_add_one (by positivity)).trans hy)).trans_eq ?_
  ring

lemma bound_loss {q e L : ℕ} (hq : 0 < q) (he : 0 < e) (hL : 0 < L) :
    loss e L (dimY q L) (q : ℝ)⁻¹ ≤ ((e:ℝ)+1) / q := by
  have h : Real.log e ≤ e := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < e by positivity)]
  have ha : (L:ℝ) ^ (1-(q:ℝ)⁻¹) ≤ L := by
    have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
    exact (Real.rpow_le_rpow_of_exponent_le h1 (sub_le_self _ (by positivity))).trans_eq
      (Real.rpow_one _)
  have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ (q:ℝ)⁻¹ by positivity)
  have hy := mul_le_mul ha (power_decay hq (Nat.mul_pos hL hq)) (by positivity) (by positivity)
  have hL' : (L:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, mul_inv, ← mul_assoc (L:ℝ), mul_inv_cancel₀ hL', one_mul] at hy
  unfold loss dimY
  refine (add_le_add hx ((log_add_one (by positivity)).trans hy)).trans_eq ?_
  ring

lemma bits_budget {m e h r q : ℕ} (hr : 0 < r) (hq : q = width m e h r)
    {x : ℝ} (hx : x ≤ (2*(e:ℝ) + (m:ℝ)^2 + h + 1) / q) :
    bits x ≤ (r:ℝ)⁻¹ := by
  have hw : (q:ℝ) = 2 + 2 * (r:ℝ) * (2 * (e:ℝ) + (m:ℝ)^2 + h + 1) := by
    rw [hq, width]
    push_cast
    rfl
  have hq' : 0 < (q:ℝ) := by rw [hw]; positivity
  have hr' : 0 < (r:ℝ) := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [bits, div_le_iff₀ hl]
  refine hx.trans ?_
  calc
    _ ≤ (r:ℝ)⁻¹ * (1/2) := by
      rw [div_le_iff₀ hq']
      field_simp
      linarith [hw]
    _ ≤ _ := mul_le_mul_of_nonneg_left log2_half (by positivity)

/-- The same explicit dimensions control both tails of (3). -/
theorem dimensions {m e h r : ℕ} (he : 0 < e) (hh : 0 < h) (hr : 0 < r) :
    let q := width m e h r
    let L := h * q
    let s := (q:ℝ)⁻¹
    2 ≤ L ∧ 0 < s ∧ s < 1 ∧
    bits (penalty m (dimZ q) e s) + bits (loss e L (dimY q L) s) ≤ (r:ℝ)⁻¹ ∧
    bits (Real.log (1 + (h:ℝ)^2 / L)) ≤ (r:ℝ)⁻¹ := by
  intro q L s
  have hq : 2 ≤ q := width_two _ _ _ _
  have hq' : 0 < q := lt_of_lt_of_le (by decide) hq
  have hL : 2 ≤ L := hq.trans (Nat.le_mul_of_pos_left q hh)
  have hL' : 0 < L := lt_of_lt_of_le (by decide) hL
  refine ⟨hL,by unfold s; positivity,?_,?_,?_⟩
  · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hq)
  · rw [bits, bits, ← add_div]
    apply bits_budget (m := m) (e := e) (h := h) (q := q) hr rfl
    refine (add_le_add (bound_penalty hq' he m) (bound_loss hq' he hL')).trans ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) h]
  · apply bits_budget (m := m) (e := e) (h := h) (q := q) hr rfl
    refine (log_add_one (by positivity)).trans ?_
    have ht : (h:ℝ)^2 / L = (h:ℝ) / q := by
      unfold L
      rw [Nat.cast_mul]
      field_simp
    rw [ht]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) e, sq_nonneg (m:ℝ)]

#print axioms dimensions
#print axioms integer_offset
end QGapCompiler
