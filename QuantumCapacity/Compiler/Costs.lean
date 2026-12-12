import QuantumCapacity.Compiler.Bounds

/-! One explicit integral choice of the physical dimensions for the
large-gap reduction. The overhead is known exactly in bits. Both error
bounds are independent of the number of copies. -/
noncomputable section
namespace QuantumCapacity.Compiler
open QGapCompiler

def power (e k : ℕ) := 2 * e * k
def dim (e k : ℕ) := 2 ^ power e k
def expo (e : ℕ) : ℝ := (2 * (e : ℝ))⁻¹
def width (h : ℕ) := h * (h + 1)
def offset (m e h : ℕ) := power e (2*m) + power e (width h)

theorem expo_range {e : ℕ} (he : 0 < e) : expo e ∈ Set.Ioo (0:ℝ) 1 := by
  have h : (1:ℝ) ≤ e := by exact_mod_cast he
  exact ⟨by unfold expo; positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

theorem dim_pos (e k : ℕ) : 0 < dim e k := pow_pos (by norm_num) _

theorem width_ge {h : ℕ} (hh : 0 < h) : 2 ≤ width h := by
  calc
    2 = 1 * 2 := by norm_num
    _ ≤ width h := Nat.mul_le_mul hh (by omega)

theorem dim_rpow {e : ℕ} (he : 0 < e) (k : ℕ) :
    (dim e k : ℝ) ^ (-expo e) = ((2:ℝ)^k)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), dim, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hc : ((power e k : ℕ) : ℝ) * expo e = (k : ℝ) := by
    have : (e : ℝ) ≠ 0 := by positivity
    unfold power expo
    push_cast
    field_simp
  rw [hc, Real.rpow_natCast]

theorem bits_log_pow (n : ℕ) :
    bits (Real.log ((2^n : ℕ) : ℝ)) = (n:ℝ) := by
  rw [bits, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem overhead_eq (m e h : ℕ) :
    overhead (dim e (2*m)) (dim e (width h)) = (offset m e h : ℝ) := by
  simp only [overhead, dim, bits_log_pow, offset, Nat.cast_add]

private theorem log_budget {e : ℕ} (he : 0 < e) :
    expo e * Real.log e ≤ Real.log 2 / 2 := by
  have hle : (e:ℝ) ≤ 2^e := by exact_mod_cast (Nat.lt_two_pow_self (n := e)).le
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  have hpos : (0:ℝ) < 2 * e := by positivity
  rw [expo, inv_mul_le_iff₀ hpos]
  linarith

private theorem entropy_budget {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    bits (expo e * Real.log e + Real.log (1 + r)) ≤ 3/2 := by
  rw [bits, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith [log_budget he, Real.log_le_log (by positivity : (0:ℝ) < 1 + r)
    (show 1+r ≤ 2 by linarith)]

theorem upper_budget (m : ℕ) {e L : ℕ} (he : 0 < e) (hl : 1 ≤ L) :
    upperLoss m (dim e (2*m)) e L (dim e L) (expo e) (expo e) ≤ 3 := by
  have hm : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hm' : (m:ℝ)^2 ≤ 2^(2*m) := by
    rw [mul_comm 2 m, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hm _
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  have hn : (L:ℝ)^(1-expo e) ≤ 2^L := calc
    _ ≤ (L:ℝ)^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hl'
      (sub_le_self _ (expo_range he).1.le)
    _ ≤ _ := by rw [Real.rpow_one]; exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  rw [upperLoss, penalty, loss, dim_rpow he, dim_rpow he]
  have h₁ := entropy_budget he (r := (m:ℝ)^2 * ((2:ℝ)^(2*m))⁻¹) (by positivity)
    (by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hm')
  have h₂ := entropy_budget he (r := (L:ℝ)^(1-expo e) * ((2:ℝ)^L)⁻¹) (by positivity)
    (by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hn)
  linarith

theorem lower_budget {h : ℕ} (hh : 0 < h) : lowerLoss h (width h) ≤ 1 := by
  have hw : (0:ℝ) < width h := by unfold width; positivity
  have ht : (h:ℝ)^2 / width h ≤ 1 := by
    rw [div_le_one hw, width]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) h]
  rw [lowerLoss, bits, div_le_one (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  exact Real.log_le_log (by positivity) (by linarith)

end QuantumCapacity.Compiler
end
