import QGapSpectrumBridgeFourth
import QGapReadbackTags
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Q18. A uniform power bound for the actual rounding and readback constants

The square roots, denominators, and bit-entropy terms in Q8–Q12 keep their
original definitions. The small parameter is x = 2^(-j), with j at least 64.
Most estimates hold on the whole real interval, not only the dyadic sequence.
-/

open Real QGapFourth QGapNoise QGapNoise.Flagged QGap.Readback.Tags
noncomputable section
namespace QGap.Small

def γ (x : ℝ) := x^32
def β (x : ℝ) := x^65
def ρ (x : ℝ) := x^4
def B (x : ℝ) := β x * (γ x)^2
def C (x : ℝ) := 1 - bh (γ x) / log 2
def δ (x : ℝ) := 6 * ((γ x)^2)^3
def z₀ (x : ℝ) := δ x + 2*ρ x*C x
def K (x : ℝ) := (1+ρ x) / √(γ x)
def fee (x : ℝ) := roundFee (ρ x) (γ x) (z₀ x)
def enrichment (x : ℝ) := e₁ (γ x) (δ x) (ρ x)
def remainder (x : ℝ) := R₄ (γ x) (δ x) (fee x) (K x) (enrichment x)
def error (x : ℝ) := η (γ x) (δ x) (fee x) (K x) (ρ x) (β x)
def enlarged (x : ℝ) := max (error x) (δ x + 2*ρ x + 2*ρ x*C x)
def weightedError (x : ℝ) := e₄ (enrichment x) (error x)
def biasError (x : ℝ) := e5 (enlarged x)

structure Tiny (x : ℝ) : Prop where
  pos : 0 < x
  bound : x ≤ 1/2^64

variable {x : ℝ}

theorem B_eq (x : ℝ) : B x = x^129 := by unfold B β γ; ring

theorem γ_sq (x : ℝ) : (γ x)^2 = x^64 := by unfold γ; ring

theorem γ_four (x : ℝ) : (γ x)^4 = x^128 := by unfold γ; ring

theorem γ_six (x : ℝ) : (γ x)^6 = x^192 := by unfold γ; ring

theorem δ_eq (x : ℝ) : δ x = 6*x^192 := by unfold δ γ; ring

namespace Tiny
variable (h : Tiny x)
include h

theorem unit : x ≤ 1 := h.bound.trans (by norm_num)

theorem shrink (n m : ℕ) (hn : m < n) :
    1000000*x^n ≤ x^m := by
  have h1 := pow_le_pow_of_le_one h.pos.le h.unit (show m+1 ≤ n from hn)
  rw [pow_succ] at h1
  have h2 : 1000000*x ≤ 1 := by linarith only [h.bound]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (pow_nonneg h.pos.le m)]

theorem tiny (n : ℕ) (hn : 0 < n) : 1000000*x^n ≤ 1 := by
  simpa only [pow_zero] using h.shrink n 0 hn

theorem hγ : 0 < γ x := pow_pos h.pos _

theorem hρ : 0 < ρ x := pow_pos h.pos _

theorem hsmall : (γ x)^2 ≤ 1/12 := by
  rw [γ_sq]
  linarith only [h.tiny 64 (by decide)]

theorem hrho : 3*ρ x < 1/2 := by
  rw [ρ]
  linarith only [h.tiny 4 (by decide)]

theorem hβ : β x ∈ Set.Icc 0 ((γ x)^2) := by
  rw [γ_sq,β]
  exact ⟨(pow_pos h.pos _).le,pow_le_pow_of_le_one h.pos.le h.unit (by decide)⟩

theorem C_bounds : C x ∈ Set.Icc 0 ((γ x)^2) := by
  have hl := log_two_gt_d9
  have hc := Flagged.scalar h.hsmall
  change 2 * log 2 * C x ≤ _ at hc
  refine ⟨sub_nonneg.mpr ((div_le_one (by linarith : 0 < log 2)).mpr binEntropy_le_log_two),?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*log 2 by linarith)
  linarith only [hc,mul_le_mul_of_nonneg_right h.hsmall (sq_nonneg (γ x)),
    mul_le_mul_of_nonneg_right hl.le (sq_nonneg (γ x)),sq_nonneg (γ x)]

theorem z_bounds : z₀ x ∈ Set.Icc 0 (3*x^68) := by
  have hx := h.pos
  have hc := h.C_bounds
  rw [γ_sq] at hc
  rw [z₀,δ_eq,ρ]
  refine ⟨add_nonneg (by positivity) (mul_nonneg (by positivity) hc.1),?_⟩
  linarith only [mul_le_mul_of_nonneg_left hc.2 (show 0 ≤ x^4 by positivity),
    h.shrink 192 68 (by decide),pow_nonneg hx.le 68]

theorem sqrt_γ : √(γ x) = x^16 := by
  rw [show γ x = (x^16)^2 by unfold γ; ring,sqrt_sq (pow_nonneg h.pos.le _)]

theorem K_bounds : K x ∈ Set.Icc 0 (2/x^16) := by
  have hx := h.pos
  rw [K,h.sqrt_γ,ρ]
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ (by positivity)⟩
  linarith only [h.tiny 4 (by decide)]

end Tiny

/- These three quantities are just the arguments passed by roundFee. -/
private def UA (x : ℝ) := 8*(1024*((γ x)^2)^2)/(ρ x)^2
private def UB (x : ℝ) := UA x / ((γ x)^2)^2
private def EL (x : ℝ) :=
  4*ρ x+(γ x)^2+2*(1024*((γ x)^2)^2)/(ρ x*(γ x)^2)
private def EP (x : ℝ) := (1+1/ρ x)*√(UA x*(1+UB x))
private def EQ (x : ℝ) := (1+ρ x)*√(γ x)*(1+UB x)
private def w₀ (x : ℝ) := √(log 2*z₀ x/2)
private def Dstar (x : ℝ) :=
  2*(QGapSpectrum.D₀ (ρ x) (γ x) (UA x) (UB x) (EL x)+ρ x) +
    4*K x*(4*w₀ x + 2*log 2*z₀ x)

namespace Tiny
variable (h : Tiny x)
include h

private theorem UA_eq : UA x = 8192*x^120 := by
  have hx := h.pos
  rw [UA,ρ,γ_sq]
  field_simp
  ring

private theorem UB_eq : UB x = 8192/x^8 := by
  have hx := h.pos
  rw [UB,h.UA_eq,γ_sq]
  field_simp

private theorem UB_upper : 1 + UB x ≤ 8193/x^8 := by
  have hx := h.pos
  rw [h.UB_eq]
  field_simp
  linarith only [h.tiny 8 (by decide)]

private theorem EL_bound : EL x ≤ 5*x^4 := by
  have hx := h.pos
  have he : EL x = 4*x^4 + x^64 + 2048*x^60 := by
    rw [EL,γ_sq,ρ]
    field_simp
    ring
  rw [he]
  linarith only [h.shrink 64 4 (by decide),h.shrink 60 4 (by decide),pow_nonneg hx.le 4]

private theorem EP_bound : EP x ≤ 32768*x^52 := by
  have hx := h.pos
  have hu : 1 + 1/ρ x ≤ 2/x^4 := by
    rw [ρ]
    field_simp
    linarith only [h.tiny 4 (by decide)]
  have hv : √(UA x*(1+UB x)) ≤ 16384*x^56 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [h.UA_eq]
    apply (mul_le_mul_of_nonneg_left h.UB_upper (show 0 ≤ 8192*x^120 by positivity)).trans
    field_simp
    norm_num
  rw [EP]
  apply (mul_le_mul hu hv (sqrt_nonneg _) (by positivity)).trans
  field_simp
  norm_num

private theorem EQ_bound : EQ x ≤ 32768*x^8 := by
  have hx := h.pos
  have hu : 1+ρ x ≤ 2 := by rw [ρ]; linarith only [h.tiny 4 (by decide)]
  rw [EQ,h.sqrt_γ]
  have hv : 0 ≤ 1+UB x := by rw [h.UB_eq]; positivity
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hu (show 0 ≤ x^16 by positivity)) h.UB_upper
    hv (by positivity)).trans
  field_simp
  norm_num

private theorem D₀_bound : QGapSpectrum.D₀ (ρ x) (γ x) (UA x) (UB x) (EL x) ≤ 6*x^4 := by
  change EL x + EP x + EQ x ≤ _
  linarith only [h.EL_bound,h.EP_bound,h.EQ_bound,
    h.shrink 52 4 (by decide),h.shrink 8 4 (by decide),pow_nonneg h.pos.le 4]

private theorem w_bound : w₀ x ≤ 2*x^34 := by
  have hx := h.pos
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_right log_two_le h.z_bounds.1,h.z_bounds.2,
    pow_nonneg hx.le 68]

private theorem Kw_bound : K x * w₀ x ≤ 4*x^18 := by
  have hx := h.pos
  apply (mul_le_mul h.K_bounds.2 h.w_bound (sqrt_nonneg _) (by positivity)).trans
  field_simp
  norm_num

private theorem Kz_bound : K x * (log 2 * z₀ x) ≤ 6*x^52 := by
  have hx := h.pos
  have hz := h.z_bounds
  have hu : log 2 * z₀ x ≤ 3*x^68 :=
    (mul_le_of_le_one_left hz.1 log_two_le).trans hz.2
  apply (mul_le_mul h.K_bounds.2 hu (mul_nonneg (by positivity) hz.1) (by positivity)).trans
  field_simp
  norm_num

private theorem Dstar_bound : Dstar x ≤ 16*x^4 := by
  rw [Dstar,show ρ x = x^4 from rfl]
  change 2*(QGapSpectrum.D₀ (ρ x) (γ x) (UA x) (UB x) (EL x)+x^4) + _ ≤ _
  linarith only [h.D₀_bound,h.Kw_bound,h.Kz_bound,h.shrink 18 4 (by decide),
    h.shrink 52 4 (by decide),pow_nonneg h.pos.le 4]

theorem fee_bounds : fee x ∈ Set.Icc 0 (17*x^2) := by
  refine ⟨roundFee_nonneg h.hρ h.hγ h.z_bounds.1,?_⟩
  change 2*x^4 + 10000*Dstar x + 4*√(Dstar x) + 4*K x*w₀ x ≤ _
  have hs : √(Dstar x) ≤ 4*x^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [h.Dstar_bound]
  linarith only [h.Dstar_bound,hs,h.Kw_bound,h.shrink 4 2 (by decide),
    h.shrink 18 2 (by decide),sq_nonneg x]

private theorem scaled_deficit : 2*δ x / (γ x)^2 = 12*x^128 := by
  have hx := h.pos
  rw [δ_eq,γ_sq]
  field_simp
  norm_num

theorem enrichment_bounds : enrichment x ∈ Set.Icc 0 (5*x^4) := by
  have hx := h.pos
  have hp : 0 < 1-2*x^4 := by linarith only [h.tiny 4 (by decide)]
  rw [enrichment,e₁,h.scaled_deficit,γ_sq,ρ]
  refine ⟨div_nonneg (by positivity) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [h.shrink 64 4 (by decide),h.shrink 68 4 (by decide),
    h.shrink 128 4 (by decide),h.shrink 8 4 (by decide),pow_nonneg hx.le 4]

private theorem enrich_sqrt : √(1+enrichment x) ≤ 3/2 := by
  exact sqrt_le_iff.mpr ⟨by norm_num,by
    linarith only [h.enrichment_bounds.2,h.tiny 4 (by decide)]⟩

private theorem e₂_upper : e₂ (γ x) (δ x) (enrichment x) ≤ 9*x^2 := by
  have hx := h.pos
  have hs : √(enrichment x + x^64) ≤ 3*x^2 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    linarith only [h.enrichment_bounds.2,h.shrink 64 4 (by decide),pow_nonneg hx.le 4]
  have ht : √(1+x^64+12*x^128) ≤ 3/2 := by
    refine sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    linarith only [h.tiny 64 (by decide),h.tiny 128 (by decide)]
  rw [e₂,h.scaled_deficit,γ_sq]
  apply (mul_le_mul hs (add_le_add h.enrich_sqrt ht) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

private theorem e₃_upper : e₃ (γ x) (δ x) (fee x) (K x) (enrichment x) ≤ 80*x^2 := by
  have hx := h.pos
  have hu : K x * (γ x)^2 ≤ 2*x^48 := by
    rw [γ_sq]
    apply (mul_le_mul_of_nonneg_right h.K_bounds.2 (show 0 ≤ x^64 by positivity)).trans
    field_simp
    norm_num
  rw [e₃]
  linarith only [h.fee_bounds.2,h.e₂_upper,hu,h.shrink 48 2 (by decide),sq_nonneg x]

theorem remainder_bounds : remainder x ∈ Set.Icc 0 (28*x^130) := by
  have hx := h.pos
  have hK := h.K_bounds.1
  have hd := h.fee_bounds.1
  constructor
  · unfold remainder R₄ e₃ e₂ δ
    positivity
  · rw [remainder,R₄,γ_four,γ_six]
    linarith only [δ_eq x,mul_le_mul_of_nonneg_left h.e₃_upper (pow_nonneg hx.le 128),
      h.shrink 192 130 (by decide),pow_nonneg hx.le 130]

/-- The crucial small remainder, normalized by the actual tag scale. -/
theorem ratio : remainder x / B x ≤ 28*x := by
  rw [B_eq,div_le_iff₀ (pow_pos h.pos _)]
  linarith only [h.remainder_bounds.2]

theorem error_upper : error x ≤ 43*x := by
  have hx := h.pos
  have hq : (β x * (γ x)^2 + remainder x) / (γ x)^4 ≤ x + 28*x^2 := by
    change (B x + remainder x) / (γ x)^4 ≤ _
    rw [B_eq,γ_four,div_le_iff₀ (pow_pos hx _)]
    linarith only [h.remainder_bounds.2]
  change fee x + 42 * (β x*(γ x)^2 + remainder x) / (γ x)^4 ≤ _
  rw [mul_div_assoc]
  linarith only [hq,h.fee_bounds.2,h.shrink 2 1 (by decide),hx]

theorem enlarged_bounds : 0 < enlarged x ∧ enlarged x ≤ 43*x := by
  have hx := h.pos
  have ht : δ x + 2*ρ x + 2*ρ x*C x = z₀ x + 2*x^4 := by rw [z₀,ρ]; ring
  rw [enlarged,ht]
  refine ⟨lt_of_lt_of_le (add_pos_of_nonneg_of_pos h.z_bounds.1 (by positivity))
    (le_max_right _ _),max_le h.error_upper ?_⟩
  linarith only [h.z_bounds.2,h.shrink 68 1 (by decide),h.shrink 4 1 (by decide),hx]

theorem enlarged_small : 3 * enlarged x < 1/2 := by
  linarith only [h.enlarged_bounds.2,h.bound]

theorem weighted_bound : weightedError x ≤ 42*√x := by
  have hx := h.pos
  have hs : √(enrichment x + 4*error x) ≤ 14*√x := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hx.le]
    linarith only [h.enrichment_bounds.2,h.error_upper,h.shrink 4 1 (by decide),hx]
  rw [weightedError,e₄]
  apply (mul_le_mul hs (show 1+√(1+enrichment x) ≤ 3 by linarith only [h.enrich_sqrt])
    (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end Tiny

/-- A scalar entropy estimate in bits. Apply log t ≤ t - 1 first at
t = 1/(2√p), then at t = 1/(1-p). -/
theorem bitH_bound {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    Resampling.bitH p ≤ 2*√p := by
  have hx := sqrt_pos.mpr hp
  have hl := log_le_sub_one_of_pos (show 0 < (2*√p)⁻¹ by positivity)
  rw [log_inv,log_mul (by norm_num) hx.ne',log_sqrt hp.le] at hl
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*p by positivity)
  have ht : 2*p*(2*√p)⁻¹ = √p := by
    rw [← div_eq_mul_inv,div_eq_iff (by positivity),mul_left_comm,mul_self_sqrt hp.le]
  rw [mul_sub,ht] at hm
  have hp' := sub_pos.mpr h1
  have hr := log_le_sub_one_of_pos (inv_pos.mpr hp')
  rw [log_inv] at hr
  have hs := mul_le_mul_of_nonneg_left hr hp'.le
  rw [mul_sub,mul_inv_cancel₀ hp'.ne'] at hs
  have he : p ≤ √p := by
    apply le_of_sq_le_sq _ hx.le
    rw [sq_sqrt hp.le]
    exact pow_le_of_le_one hp.le h1.le (by decide)
  rw [Resampling.bitH,div_le_iff₀ Resampling.ln2]
  linarith only [hm,hs,mul_nonneg (show 0 ≤ 2*log 2-1 by linarith [log_two_gt_d9])
    (sub_nonneg.mpr he)]

namespace Tiny
variable (h : Tiny x)
include h

theorem bias_bound : biasError x ≤ 210*√x := by
  have hx := h.pos
  have he := h.enlarged_bounds
  have hs := h.enlarged_small
  have h1 : √(enlarged x) ≤ 7*√x := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hx.le]
    linarith only [hx,he.2]
  have h2 : √(3*enlarged x) ≤ 12*√x := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hx.le]
    linarith only [hx,he.2]
  have ht : 172*x ≤ √x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt hx.le]
    linarith only [h.shrink 2 1 (by decide),hx]
  rw [biasError,e5]
  linarith only [h1,h2,he.2,ht,bitH_bound he.1 (by linarith only [hs]),
    bitH_bound (show 0 < 3*enlarged x by linarith only [he.1]) (by linarith only [hs])]

theorem total : remainder x / B x + weightedError x + biasError x ≤ 512*√x := by
  have hx : x ≤ √x := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt h.pos.le]
    exact pow_le_of_le_one h.pos.le h.unit (by decide)
  linarith only [h.ratio,h.weighted_bound,h.bias_bound,hx,h.pos]

theorem hash_log :
    log (1+2*(γ x)^2*√((γ x)^12)) / log 2 < (γ x)^6 := by
  have hx := h.hγ
  have hl := log_le_sub_one_of_pos (show 0 < 1+2*(γ x)^2*√((γ x)^12) by positivity)
  rw [show (γ x)^12 = ((γ x)^6)^2 by ring,sqrt_sq (by positivity)] at hl ⊢
  rw [div_lt_iff₀ Resampling.ln2]
  have hm : 2*(γ x)^2 < log 2 := by linarith only [h.hsmall,log_two_gt_d9]
  linarith only [hl,mul_lt_mul_of_pos_right hm (pow_pos hx 6)]

theorem collision {d : ℝ} (hd : 0 ≤ d) :
    √(log 2 * (d * (4*(γ x)^6 + 4*ρ x))) ≤ 3*√d*x^2 := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,sq_sqrt hd,ρ,γ_six]
  have hp := h.pos
  have hh := mul_le_of_le_one_left (show 0 ≤ d * (4*x^192 + 4*x^4) by positivity) log_two_le
  apply hh.trans
  have hu : 4*x^192 + 4*x^4 ≤ 9*x^4 := by
    linarith only [h.shrink 192 4 (by decide),pow_nonneg hp.le 4]
  linarith only [mul_le_mul_of_nonneg_left hu hd]

/-- The constants in the readback estimate are evaluated at the same x
as the spectral and quartic bounds. The upper bound g/2 leaves slack
in the certificate of strict rejection below g. -/
theorem rejection_half {d L W g θ Δ τ hₜ : ℝ} {k : ℕ}
    (hd : 1 ≤ d) (hl : 0 ≤ L) (hw : 0 ≤ W) (hΔ : 0 < Δ)
    (hk : L*(1/(2:ℝ)^k) < g/8)
    (ht : 2*d*W*θ / ((1/16)^2*(1/3)*Δ^2) < g/8)
    (hs : 512*√x ≤ θ) (hm : 3*L*d*x^2 < g/8)
    (hτ : τ ≤ (γ x)^6) (hcost : τ*hₜ ≤ (γ x)^6) :
    d * W * tagError θ (B x) (remainder x) (weightedError x) (biasError x) Δ +
      L*(1/(2:ℝ)^k + √(log 2 * (d * (2*τ*hₜ + 2*τ + 4*ρ x)))) < g/2 := by
  have hd' : 0 ≤ d := by linarith only [hd]
  have htag : d*W*tagError θ (B x) (remainder x) (weightedError x) (biasError x) Δ ≤
      2*(2*d*W*θ / ((1/16)^2*(1/3)*Δ^2)) := by
    rw [tagError,← mul_div_assoc (d*W),← mul_div_assoc 2 (2*d*W*θ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he : 2*(θ+remainder x/B x+weightedError x+biasError x) ≤ 4*θ := by
      linarith only [hs,h.total]
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hd' hw)]
  have hc : √(log 2 * (d * (2*τ*hₜ + 2*τ + 4*ρ x))) ≤ 3*d*x^2 := by
    have hsqrt : √d ≤ d := sqrt_le_iff.mpr ⟨hd',by nlinarith only [hd]⟩
    refine (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show 2*τ*hₜ+2*τ+4*ρ x ≤ 4*(γ x)^6+4*ρ x by linarith only [hτ,hcost]) hd')
      Resampling.ln2.le)).trans ((h.collision hd').trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
      (sq_nonneg _)
  linarith only [htag,ht,hk,hm,mul_le_mul_of_nonneg_left hc hl]

theorem eq34 {d L W g θ Δ : ℝ} {k : ℕ}
    (hd : 1 ≤ d) (hl : 0 ≤ L) (hw : 0 ≤ W) (hΔ : 0 < Δ)
    (hk : L*(1/(2:ℝ)^k) < g/8)
    (ht : 2*d*W*θ / ((1/16)^2*(1/3)*Δ^2) < g/8)
    (hs : 512*√x ≤ θ) (hm : 3*L*d*x^2 < g/8) :
    d * W * tagError θ (B x) (remainder x) (weightedError x) (biasError x) Δ +
      L*(1/(2:ℝ)^k + √(log 2 * (d*(4*(γ x)^6+4*ρ x)))) < g ∧
    log (1+2*(γ x)^2*√((γ x)^12)) / log 2 < (γ x)^6 := by
  have hg : 0 < g := by
    linarith only [hk,show 0 ≤ L*(1/(2:ℝ)^k) by positivity]
  have H := h.rejection_half hd hl hw hΔ hk ht hs hm (le_refl ((γ x)^6))
    (hₜ := 1) (by rw [mul_one])
  rw [show 2*(γ x)^6*1+2*(γ x)^6 = 4*(γ x)^6 by ring] at H
  exact ⟨H.trans (by linarith),h.hash_log⟩

end Tiny

end QGap.Small
end

namespace QGap.Small

/-- The exponent is one larger than the floor of the binary logarithm
of the rounded target. Only exact rational and natural operations occur. -/
def exponent (a : ℚ) := (⌈a⌉₊).log2 + 1

/-- The first choice uses the number of tests, before computing the tag gap. -/
def bits (L : ℕ) (g : ℚ) : ℕ := exponent ((8*L:ℚ)/g)

/-- After the finite tags have been computed, select the rational slack. -/
def slack (d W : ℕ) (g Δ : ℚ) : ℚ :=
  1 / (2 + 16*d*W / (g*((1/16)^2*(1/3)*Δ^2)))

/-- j = 2 m. The ceiling formula is deliberately conservative and only
uses rational arithmetic. -/
def halfIndex (d L : ℕ) (g θ : ℚ) : ℕ :=
  max 32 (max (exponent (512/θ)) (exponent ((24*L*d : ℚ)/g)))

def scale (m : ℕ) : ℚ := 1 / 2^(2*m)

private theorem ceil_lt_exp {a : ℚ} {m : ℕ} (h : exponent a ≤ m) :
    (a : ℝ) < 2^m := by
  have hh : a < (2:ℚ)^m := by
    apply (Nat.le_ceil a).trans_lt
    exact_mod_cast ((Nat.lt_log2_self (n := ⌈a⌉₊)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) h))
  exact_mod_cast hh

theorem bits_ok (L : ℕ) {g : ℚ} (hg : 0 < g) :
    0 < bits L g ∧ (L : ℝ) * (1/2^(bits L g)) < (g:ℝ)/8 := by
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have ht := ceil_lt_exp (a := 8*L/g) (m := bits L g) le_rfl
  push_cast at ht
  rw [div_lt_iff₀ hg'] at ht
  refine ⟨Nat.succ_pos _,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [ht]

theorem slack_ok (d W : ℕ) {g Δ : ℚ} (hg : 0 < g) (hΔ : 0 < Δ) :
    (slack d W g Δ : ℝ) ∈ Set.Ioo 0 1 ∧
      2*(d:ℝ)*W*slack d W g Δ / ((1/16)^2*(1/3)*(Δ:ℝ)^2) < (g:ℝ)/8 := by
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have hΔ' : (0:ℝ) < Δ := by exact_mod_cast hΔ
  rw [slack]
  push_cast
  constructor
  · refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
    have hh : 0 ≤ 16*(d:ℝ)*W / ((g:ℝ)*((1/16)^2*(1/3)*(Δ:ℝ)^2)) := by positivity
    linarith only [hh]
  · field_simp
    nlinarith only [show 0 < (g:ℝ)*(Δ:ℝ)^2 by positivity]

theorem halfIndex_ok (d L : ℕ) {g θ : ℚ} (hg : 0 < g) (ht : 0 < θ) :
    let m := halfIndex d L g θ
    let x : ℝ := scale m
    64 ≤ 2*m ∧ Tiny x ∧ 512*√x ≤ θ ∧ 3*(L:ℝ)*d*x^2 < (g:ℝ)/8 := by
  let m := halfIndex d L g θ
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have ht' : (0:ℝ) < θ := by exact_mod_cast ht
  have hm : 32 ≤ m := le_max_left _ _
  have hm' : 64 ≤ 2*m := by omega
  have hh := ceil_lt_exp (a := 512/θ) (m := m) ((le_max_left _ _).trans (le_max_right _ _))
  have hi := ceil_lt_exp (a := 24*L*d/g) (m := m) ((le_max_right _ _).trans (le_max_right _ _))
  push_cast at hh hi
  rw [div_lt_iff₀ ht'] at hh
  rw [div_lt_iff₀ hg'] at hi
  have he : (scale m : ℝ) = 1/2^(2*m) := by simp only [scale,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_ofNat]
  have hu : Tiny (scale m) := by
    rw [he]
    exact ⟨by positivity,one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hm')⟩
  have hs : √(scale m : ℝ) = 1/2^m := by
    rw [he,mul_comm 2 m,pow_mul,← one_div_pow,sqrt_sq (by positivity)]
  refine ⟨hm',hu,?_,?_⟩
  · rw [hs,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hh]
  · have hu' : (scale m : ℝ)^2 ≤ 1/2^m := by
      apply (pow_le_of_le_one hu.pos.le hu.unit (by decide : 2 ≠ 0)).trans
      rw [he]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    apply (mul_le_mul_of_nonneg_left hu' (show 0 ≤ 3*(L:ℝ)*d by positivity)).trans_lt
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hi]

def chooseX (d L W : ℕ) (g Δ : ℚ) : ℚ :=
  scale (halfIndex d L g (slack d W g Δ))

/-- Explicit computable inputs for (34). The choice of k is independent
of the tag separation Δ, which itself may depend on k. -/
theorem parameters (d L W : ℕ) {g Δ : ℚ} (hd : 0 < d) (hg : 0 < g) (hΔ : 0 < Δ) :
    let k := bits L g
    let θ : ℝ := slack d W g Δ
    let x : ℝ := chooseX d L W g Δ
    0 < k ∧ θ ∈ Set.Ioo 0 1 ∧ Tiny x ∧ 3*ρ x < 1/2 ∧ 3*enlarged x < 1/2 ∧
      (d:ℝ)*W*tagError θ (B x) (remainder x) (weightedError x) (biasError x) Δ +
        L*(1/(2:ℝ)^k + √(log 2 * (d*(4*(γ x)^6+4*ρ x)))) < g ∧
      log (1+2*(γ x)^2*√((γ x)^12)) / log 2 < (γ x)^6 := by
  obtain ⟨hk,hk'⟩ := bits_ok L hg
  obtain ⟨ht,ht'⟩ := slack_ok d W hg hΔ
  obtain ⟨_,hx,hs,hm⟩ := halfIndex_ok d L hg
    (show 0 < slack d W g Δ by exact_mod_cast ht.1)
  exact ⟨hk,ht,hx,hx.hrho,hx.enlarged_small,hx.eq34 (by exact_mod_cast hd)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hΔ) hk' ht' hs hm⟩

#print axioms Tiny.ratio
#print axioms Tiny.total
#print axioms Tiny.eq34
#print axioms parameters

end QGap.Small
