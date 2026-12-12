import QuantumCapacity.Signal.Rational
import QGapFeeProduct

/-! A single rational fee table for an entire physical alphabet.
Rounding costs at most one bit per call, independent of the blocklength. -/
namespace QuantumCapacity.Signal
open QGap.Small QGap.Letter QGap.Readback.Tags
open QGapSignals (bitH)

def flagQ (u : ℚ) : ℚ := 1/2 + 1/16*u
def rateQ (v : ℚ) : ℚ := 1/3 + flagQ v/3
def priceQ (u v : ℚ) : ℚ := 1/4 + 1/16*(1/2)*u + 1/16*(1/3)*v/2 +
    ((1/16)^2*(1/3)/2)*(u^2 + v^2)

def positiveQ (a : Plan) (u v : ℚ) := a.t^2 *
  (1 + a.base^65 * flagQ u - (a.base^32)^2 * (rateQ v + a.base^65 * priceQ u v))

def siteApprox (a : Plan) (r : ℕ) (u v : ℚ) :=
  positiveQ a u v * entropyUpper r a.t - (1 - rateQ v) * entropyUpper r a.u

theorem cast_flag (u : ℚ) : (flagQ u : ℝ) = meanFlag u := by
  unfold flagQ meanFlag; push_cast; ring

theorem cast_rate (v : ℚ) : (rateQ v : ℝ) = meanRate v := by
  unfold rateQ meanRate; push_cast; rw [cast_flag]

theorem cast_price (u v : ℚ) : (priceQ u v : ℝ) = price u v := by
  unfold priceQ price c; push_cast; ring

theorem cast_positive (a : Plan) (u v : ℚ) :
    (positiveQ a u v : ℝ) =
      a.τ * (1 + β a.x * meanFlag u - (γ a.x)^2 * (meanRate v + β a.x * price u v)) := by
  unfold positiveQ
  push_cast
  rw [cast_flag, cast_rate, cast_price]
  rfl

theorem site_fee_eq (a : Plan) (u v : ℚ) :
    siteFee a u v = (positiveQ a u v : ℝ) * bitH a.t - (1 - meanRate v) * bitH a.u := by
  rw [siteFee, cast_positive]
  ring

theorem site_weights (a : Plan) {u v : ℚ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    (positiveQ a u v : ℝ) ∈ Set.Icc (0:ℝ) 1 ∧
      1 - meanRate v ∈ Set.Icc (0:ℝ) 1 := by
  have huu : (u:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast hu.1, by exact_mod_cast hu.2⟩
  have hvv : (v:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast hv.1, by exact_mod_cast hv.2⟩
  have hf := QGap.FlagBridge.flag_range hu
  have hr : meanRate v ∈ Set.Icc (0:ℝ) 1 := by
    unfold meanRate
    constructor <;> linarith [(QGap.FlagBridge.flag_range hv).1,(QGap.FlagBridge.flag_range hv).2]
  have hp : price u v ∈ Set.Icc (0:ℝ) 1 := by
    unfold price c
    constructor <;> nlinarith only [huu.1,huu.2,hvv.1,hvv.2,sq_nonneg (u:ℝ),sq_nonneg (v:ℝ),
      mul_nonneg huu.1 (sub_nonneg.mpr huu.2),mul_nonneg hvv.1 (sub_nonneg.mpr hvv.2)]
  have hb := a.tiny.hβ
  have hg := a.tiny.hsmall
  have hb' : β a.x ≤ 1 := hb.2.trans (hg.trans (by norm_num))
  have hw : β a.x * meanFlag u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hb.1 (by linarith), (mul_le_of_le_one_left (by linarith : 0 ≤ meanFlag u) hb').trans (by linarith)⟩
  have ht : 0 ≤ meanRate v + β a.x * price u v :=
    add_nonneg hr.1 (mul_nonneg hb.1 hp.1)
  have ht' : meanRate v + β a.x * price u v ≤ 2 := by
    linarith [(mul_le_of_le_one_left hp.1 hb').trans hp.2, hr.2]
  have hl := mul_nonneg (sq_nonneg (γ a.x)) ht
  have hl' := mul_le_mul hg ht' ht (by norm_num)
  rw [cast_positive]
  refine ⟨⟨mul_nonneg a.τ_bounds.1.le (by linarith [hw.1]), ?_⟩,
    sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
  exact (mul_le_mul_of_nonneg_left (show 1 + _ - _ ≤ (2:ℝ) by linarith [hw.2])
    a.τ_bounds.1.le).trans (by rw [mul_comm]; exact a.levels.τ_hi)

theorem site_control (a : Plan) {r : ℕ} (hr : 0 < r) {u v : ℚ}
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    |(siteApprox a r u v:ℝ)| ≤ 3 ∧
      |(siteApprox a r u v:ℝ) - siteFee a u v| ≤ 2/r := by
  obtain ⟨⟨hp,hp'⟩,hn,hn'⟩ := site_weights a hu hv
  have h₁ : 0 < a.t := by exact_mod_cast a.pair.2.1
  have h₂ : a.t < a.u := by exact_mod_cast a.pair.2.2.1
  have h₃ : a.u < 1 := by exact_mod_cast a.pair.2.2.2.1.trans (by norm_num : (1:ℝ)/2 < 1)
  have ht := entropyUpper_range hr h₁ (h₂.trans h₃)
  have hy := entropyUpper_range hr (h₁.trans h₂) h₃
  have hu' := entropyUpper_bounds hr (h₁.trans h₂) h₃
  have hv' := entropyUpper_bounds hr h₁ (h₂.trans h₃)
  have bound (c x : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 3) :
      c*x ∈ Set.Icc (0:ℝ) 3 :=
    ⟨mul_nonneg hc hx.1, (mul_le_of_le_one_left hx.1 hc').trans hx.2⟩
  have err (c x y : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hx : y ≤ x ∧ x ≤ y + 2/r) :
      c*(x-y) ∈ Set.Icc (0:ℝ) (2/r) :=
    ⟨mul_nonneg hc (sub_nonneg.mpr hx.1),
      (mul_le_of_le_one_left (sub_nonneg.mpr hx.1) hc').trans (by linarith [hx.2])⟩
  rw [siteApprox, site_fee_eq]
  push_cast
  rw [cast_rate]
  constructor
  · obtain ⟨p,p'⟩ := bound _ _ hp hp' ht
    obtain ⟨q,q'⟩ := bound _ _ hn hn' hy
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨p,p'⟩ := err _ _ _ hp hp' hv'
    obtain ⟨q,q'⟩ := err _ _ _ hn hn' hu'
    rw [abs_le]; constructor <;> linarith

end QuantumCapacity.Signal
