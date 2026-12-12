import QGapLetterGap
import QGapPerfectPlan

/-! An explicit rational approximation of the binary entropy. The
calculation uses integer powers, ceilings and the binary length of a
natural number. No comparison of unknown real logarithms is required. -/
namespace QuantumCapacity.Signal
open QGap.Small Real
open QGapSignals (bitH)

def logUpper (r : ℕ) (p : ℚ) : ℚ := (exponent (p⁻¹ ^ r) : ℚ) / r

def entropyUpper (r : ℕ) (p : ℚ) : ℚ :=
  p * logUpper r p + (1-p) * logUpper r (1-p)

private theorem exponent_bounds {x : ℚ} (hx : 1 ≤ x) :
    log (x:ℝ) ≤ (exponent x : ℝ) * log 2 ∧
    (exponent x : ℝ) * log 2 ≤ log (x:ℝ) + 2 * log 2 := by
  have hp : (0 : ℚ) < x := by linarith
  have hc : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hp
  have h₁ : x ≤ (2:ℚ)^(exponent x) :=
    (Nat.le_ceil x).trans (by exact_mod_cast (Nat.lt_log2_self (n := ⌈x⌉₊)).le)
  have h₂ : (2:ℚ)^(exponent x) ≤ 4*x := by
    rw [exponent, pow_succ]
    have h : (2:ℚ)^⌈x⌉₊.log2 ≤ (⌈x⌉₊:ℚ) := by exact_mod_cast Nat.log2_self_le hc.ne'
    linarith [Nat.ceil_lt_add_one hp.le]
  have h₁' := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast hp)
    (show (x:ℝ) ≤ (2:ℝ)^(exponent x) by exact_mod_cast h₁)
  have h₂' := Real.log_le_log (show (0:ℝ) < 2^(exponent x) by positivity)
    (show (2:ℝ)^exponent x ≤ 4*x by exact_mod_cast h₂)
  rw [Real.log_pow] at h₁'
  rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num,
      Real.log_mul (by norm_num) (by exact_mod_cast hp.ne'), Real.log_pow] at h₂'
  exact ⟨h₁', by push_cast at h₂'; linarith⟩

theorem logUpper_bounds {r : ℕ} (hr : 0 < r) {p : ℚ} (hp : 0 < p) (hp' : p ≤ 1) :
    let L := -Real.log (p:ℝ) / Real.log 2
    L ≤ (logUpper r p : ℝ) ∧ (logUpper r p : ℝ) ≤ L + 2/r := by
  have hi : (1:ℚ) ≤ p⁻¹ := one_le_inv₀ hp |>.mpr hp'
  obtain ⟨h₁, h₂⟩ := exponent_bounds (one_le_pow₀ hi (n := r))
  push_cast at h₁ h₂
  rw [Real.log_pow, Real.log_inv] at h₁ h₂
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : (0:ℝ) < r := by positivity
  dsimp only [logUpper]
  push_cast
  generalize exponent (p⁻¹ ^ r) = m at *
  constructor <;> field_simp <;> linarith

theorem entropyUpper_bounds {r : ℕ} (hr : 0 < r)
    {p : ℚ} (hp : 0 < p) (hp' : p < 1) :
    bitH p ≤ (entropyUpper r p : ℝ) ∧ (entropyUpper r p : ℝ) ≤ bitH p + 2/r := by
  obtain ⟨hu,hv⟩ := logUpper_bounds hr hp hp'.le
  obtain ⟨hw,hz⟩ := logUpper_bounds hr (sub_pos.mpr hp') (sub_le_self 1 hp.le)
  have hp₀ : (0:ℝ) ≤ p := by positivity
  have hp₁ : (0:ℝ) ≤ 1 - p := sub_nonneg.mpr (by exact_mod_cast hp'.le)
  unfold entropyUpper bitH
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  push_cast at hw hz ⊢
  constructor
  · exact le_trans (le_of_eq (by ring))
      (add_le_add (mul_le_mul_of_nonneg_left hu hp₀) (mul_le_mul_of_nonneg_left hw hp₁))
  · exact (add_le_add (mul_le_mul_of_nonneg_left hv hp₀)
      (mul_le_mul_of_nonneg_left hz hp₁)).trans_eq (by ring)

theorem entropyUpper_range {r : ℕ} (hr : 0 < r)
    {p : ℚ} (hp : 0 < p) (hp' : p < 1) : (entropyUpper r p : ℝ) ∈ Set.Icc (0:ℝ) 3 := by
  obtain ⟨h,h'⟩ := entropyUpper_bounds hr hp hp'
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hle : bitH p ≤ 1 := (div_le_one h₂).mpr binEntropy_le_log_two
  have hnn : 0 ≤ bitH p :=
    div_nonneg (binEntropy_nonneg (by positivity) (by exact_mod_cast hp'.le)) h₂.le
  have hs : (2:ℝ) / r ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hr)
  exact ⟨hnn.trans h,by linarith⟩

end QuantumCapacity.Signal
