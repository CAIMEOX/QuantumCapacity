import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real Set Finset
noncomputable section
namespace QGapSignals

/-!
# Spectral bounds for the two weak signals in EST-Q, Q5 and Q6

The domain is real. A symmetric block with diagonal a,b and off-diagonal z
is parameterized by r = z². Entropies of blocks are in nats, with no trace
normalization. The signal entropies and mutual information are in bits.

We use explicit spectral formulas for entropy. The final section verifies
the determinant factorizations on the actual averaged signal matrices and
both partial traces of the pair. Quantum data processing and general entropy
theorems remain outside this file.
-/

def gap (a b r : ℝ) := √((a-b)^2 + 4*r)
def hi (a b r : ℝ) := (a+b + gap a b r) / 2
def lo (a b r : ℝ) := (a+b - gap a b r) / 2

/-- Characteristic polynomial of the block evaluated at an arbitrary real point. -/
theorem block_characteristic (a b z x : ℝ) :
    (hi a b (z^2) - x) * (lo a b (z^2) - x) = (a-x)*(b-x) - z^2 := by
  unfold hi lo
  have h : gap a b (z^2)^2 = (a-b)^2 + 4*z^2 := sq_sqrt (by positivity)
  linarith only [h]

theorem block_nonneg {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ≤ a*b) :
    0 ≤ lo a b r ∧ lo a b r ≤ hi a b r := by
  have hg : gap a b r ≤ a+b := (sqrt_le_left (by linarith)).2 (by linarith)
  unfold lo hi
  exact ⟨by linarith, by linarith [show 0 ≤ gap a b r from sqrt_nonneg _]⟩

def blockH (a b r : ℝ) := negMulLog (hi a b r) + negMulLog (lo a b r)
def gain (a b r : ℝ) := negMulLog a + negMulLog b - blockH a b r

lemma gap_zero {a b : ℝ} (hab : b ≤ a) : gap a b 0 = a-b := by
  rw [gap, mul_zero, add_zero, sqrt_sq (sub_nonneg.mpr hab)]

lemma gain_zero {a b : ℝ} (hab : b ≤ a) : gain a b 0 = 0 := by
  have h : hi a b 0 = a := by rw [hi,gap_zero hab]; ring
  have l : lo a b 0 = b := by rw [lo,gap_zero hab]; ring
  rw [gain, blockH, h, l, sub_self]

/-- The logarithmic ratio is convex as a function of the eigenvalue gap
at fixed positive trace c. Its secant from zero controls the derivative of gain. -/
private def logRatio (c y : ℝ) := log (c+y) - log (c-y)

private lemma logRatio_deriv {c y : ℝ} (hy : y ∈ Ico 0 c) :
    HasDerivAt (logRatio c) (2*c/(c^2-y^2)) y := by
  have hp : 0 < c+y := by linarith [hy.1, hy.2]
  have hm : 0 < c-y := sub_pos.mpr hy.2
  have hi := hasDerivAt_id' y
  have h := ((hi.const_add c).log hp.ne').sub ((hi.const_sub c).log hm.ne')
  have he : 2*c/(c^2-y^2) = 1/(c+y) - -1/(c-y) := by
    rw [sq_sub_sq]
    field_simp
    ring
  rw [he]
  exact h

private lemma logRatio_convex {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Ico 0 c) (logRatio c) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _)
  · exact fun _ hy => (logRatio_deriv hy).continuousAt.continuousWithinAt
  · exact fun _ hy => (logRatio_deriv (interior_subset hy)).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro x hx y hy hxy
    rw [(logRatio_deriv (show x ∈ Ico 0 c from ⟨hx.1.le,hx.2⟩)).deriv,
        (logRatio_deriv (show y ∈ Ico 0 c from ⟨hy.1.le,hy.2⟩)).deriv]
    apply div_le_div_of_nonneg_left (by positivity)
    · nlinarith [hy.1,hy.2]
    · nlinarith [hx.1]

private lemma gain_deriv {a b r : ℝ} (hc : 0 < a+b) (hr : r < a*b)
    (hs : 0 < (a-b)^2 + 4*r) :
    HasDerivAt (gain a b) (logRatio (a+b) (gap a b r) / gap a b r) r := by
  have hp : 0 < gap a b r := sqrt_pos.2 hs
  have hm : gap a b r < a+b := (sqrt_lt' hc).2 (by linarith)
  have hu : 0 < hi a b r := by unfold hi; linarith
  have hv : 0 < lo a b r := by unfold lo; linarith
  have hd : HasDerivAt (gap a b) (4 / (2 * gap a b r)) r := by
    have h := (((hasDerivAt_id' r).const_mul 4).const_add ((a-b)^2)).sqrt hs.ne'
    rw [mul_one] at h
    exact h
  have dhu := (hasDerivAt_negMulLog hu.ne').comp r ((hd.const_add (a+b)).div_const 2)
  have dhv := (hasDerivAt_negMulLog hv.ne').comp r ((hd.const_sub (a+b)).div_const 2)
  have hh := (dhu.add dhv).const_sub (negMulLog a + negMulLog b)
  convert hh using 1
  · rfl
  unfold hi lo logRatio
  rw [log_div (by linarith : a+b+gap a b r ≠ 0) two_ne_zero,
      log_div (by linarith : a+b-gap a b r ≠ 0) two_ne_zero]
  ring

/-- The entropy loss is convex in the squared off-diagonal entry,
including the rank-one endpoint. -/
theorem gain_convex {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ConvexOn ℝ (Icc 0 (a*b)) (gain a b) := by
  have hc := add_pos ha hb
  have hd (r : ℝ) (hr : r ∈ Ioo 0 (a*b)) :=
    gain_deriv hc hr.2 (by have := hr.1; positivity)
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · unfold gain blockH hi lo gap
    fun_prop
  · rw [interior_Icc]
    exact fun r hr => (hd r hr).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro r hr s hs hrs
    rw [(hd r hr).deriv, (hd s hs).deriv]
    have pos (x : ℝ) (hx : x ∈ Ioo 0 (a*b)) : 0 < gap a b x :=
      sqrt_pos.2 (by have := hx.1; positivity)
    have mem (x : ℝ) (hx : x ∈ Ioo 0 (a*b)) : gap a b x ∈ Ico 0 (a+b) :=
      ⟨(pos x hx).le, (sqrt_lt' hc).2 (by linarith [hx.2])⟩
    have h := (logRatio_convex hc).secant_mono (show (0:ℝ) ∈ Ico 0 (a+b) from ⟨le_rfl,hc⟩)
      (mem r hr) (mem s hs) (pos r hr).ne' (pos s hs).ne' (sqrt_le_sqrt (by linarith))
    have hz : logRatio (a+b) 0 = 0 := by simp [logRatio]
    simpa only [hz,sub_zero] using h

/-- Tangent at a diagonal block. No derivative at a zero eigenvalue is needed. -/
theorem gain_tangent {a b r : ℝ} (hb : 0 < b) (hab : b < a) (hr : 0 ≤ r)
    (hr' : r ≤ a*b) :
    (log a - log b)/(a-b) * r ≤ gain a b r := by
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [gain_zero hab.le, mul_zero]
  have ha := hb.trans hab
  have h0 := mul_pos ha hb
  have hd := gain_deriv (add_pos ha hb) h0 (by
    have : 0 < a-b := sub_pos.mpr hab
    positivity)
  have hs := (gain_convex ha hb).le_slope_of_hasDerivAt ⟨le_rfl,h0.le⟩ ⟨hr,hr'⟩ h hd
  have hl : logRatio (a+b) (a-b) = log a - log b := by
    rw [logRatio, show a+b+(a-b) = 2*a by ring, show a+b-(a-b) = 2*b by ring,
        log_mul two_ne_zero ha.ne', log_mul two_ne_zero hb.ne']
    ring
  rw [gap_zero hab.le, hl, slope_def_field, gain_zero hab.le, sub_zero, sub_zero] at hs
  exact (le_div_iff₀ h).mp hs

/-- Shannon entropy of one bit in bits. -/
def bitH (p : ℝ) := binEntropy p / log 2

/-- Entropy of the qubit with diagonal (1-t,t) and off-diagonal
x * sqrt(t(1-t)). Here x is the conditional mean of the sign. -/
def singleH (t x : ℝ) := blockH (1-t) t ((x * √(t*(1-t)))^2) / log 2

private lemma bitH_eq (t : ℝ) :
    bitH t = (negMulLog (1-t) + negMulLog t) / log 2 := by
  rw [bitH,binEntropy_eq_negMulLog_add_negMulLog_one_sub,add_comm]

private lemma ln2_pos : 0 < log 2 := log_pos (by norm_num)

/-- The scalar statement behind (8), valid also for pure conditional states. -/
theorem single_upper {t x : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (hx : |x| ≤ 1) :
    bitH t - singleH t x ≤ bitH t * x^2 := by
  have ha : 0 < 1-t := by linarith
  have hab : t ≤ 1-t := by linarith
  have hp := mul_pos ha ht
  have h := (gain_convex ha ht).2 (show (0:ℝ) ∈ Icc 0 ((1-t)*t) from ⟨le_rfl,hp.le⟩)
    (show (1-t)*t ∈ Icc 0 ((1-t)*t) from ⟨hp.le,le_rfl⟩)
    (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr hx)) (sq_nonneg x)
    (show 1-x^2+x^2=1 by ring)
  have he : gap (1-t) t ((1-t)*t) = 1 := by
    rw [gap,show (1-t-t)^2+4*((1-t)*t) = 1 by ring,sqrt_one]
  have hhi : hi (1-t) t ((1-t)*t) = 1 := by rw [hi,he]; ring
  have hlo : lo (1-t) t ((1-t)*t) = 0 := by rw [lo,he]; ring
  have hpure : blockH (1-t) t ((1-t)*t) = 0 := by simp [blockH,hhi,hlo]
  simp only [smul_eq_mul,mul_zero,zero_add,gain_zero hab] at h
  rw [gain,gain,hpure,sub_zero] at h
  rw [bitH_eq,singleH,mul_pow,sq_sqrt (mul_pos ht ha).le,mul_comm t (1-t),
      ← sub_div,div_mul_eq_mul_div,mul_comm _ (x^2)]
  exact div_le_div_of_nonneg_right h ln2_pos.le

/-- Average (8) over any finite classical side record with masses p.
The separate passage from a quantum side register to this record uses DPI. -/
theorem single_average {D : Type*} [Fintype D] (p x : D → ℝ)
    (hp : ∀ d, 0 ≤ p d) (hpt : ∑ d, p d = 1) (hx : ∀ d, |x d| ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    bitH t - ∑ d, p d * singleH t (x d) ≤ bitH t * ∑ d, p d * x d ^ 2 := by
  have h := sum_le_sum (s := univ) fun d _ =>
    mul_le_mul_of_nonneg_left (single_upper ht ht' (hx d)) (hp d)
  simpa only [mul_sub,sum_sub_distrib,← sum_mul,hpt,one_mul,mul_left_comm (p _)
    (bitH t),← mul_sum] using h

/-- Common off-diagonal entry of the even and odd parity blocks. -/
def coherence (t u γ : ℝ) := γ * √(t*(1-t)*u*(1-u))

/-- Entropy in bits of the four eigenvalues of the paired state. -/
def pairH (t u γ : ℝ) :=
  (blockH ((1-t)*(1-u)) (t*u) (coherence t u γ ^ 2) +
   blockH ((1-t)*u) (t*(1-u)) (coherence t u γ ^ 2)) / log 2

/-- Both marginals are diagonal for a fair sign and independent sign noise. -/
def pairInfo (t u γ : ℝ) := bitH t + bitH u - pairH t u γ

theorem pairInfo_eq (t u γ : ℝ) :
    pairInfo t u γ =
      (gain ((1-t)*(1-u)) (t*u) (coherence t u γ ^ 2) +
       gain ((1-t)*u) (t*(1-u)) (coherence t u γ ^ 2)) / log 2 := by
  rw [pairInfo,bitH_eq,bitH_eq,pairH]
  simp only [gain,negMulLog_mul]
  ring

private lemma log_one_sub_lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    -2*t ≤ log (1-t) := by
  have hm : 0 < 1-t := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hm)
  rw [log_inv,← one_div] at h
  have h' : 1/(1-t) ≤ 1+2*t := by
    rw [div_le_iff₀ hm]
    nlinarith
  linarith

private lemma block_lower {a b γ : ℝ} (hb : 0 < b) (hab : b < a) (hg : |γ| ≤ 1) :
    γ^2*b*(log a-log b) ≤ gain a b (γ^2*(a*b)) := by
  have ha := hb.trans hab
  have hpos := (mul_pos ha hb).le
  have hr := mul_nonneg (sq_nonneg γ) hpos
  have hr' := mul_le_of_le_one_left hpos ((sq_le_one_iff_abs_le_one γ).mpr hg)
  calc
    _ = (log a - log b)/a * (γ^2*(a*b)) := by field_simp
    _ ≤ (log a - log b)/(a-b) * (γ^2*(a*b)) := by
      apply mul_le_mul_of_nonneg_right _ hr
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr (log_le_log hb hab.le))
        (sub_pos.mpr hab) (sub_le_self _ hb.le)
    _ ≤ _ := gain_tangent hb hab hr hr'

private lemma paired_block_lower {t u γ p q : ℝ} (ht : 0 < t) (htu : t < u)
    (hu : u < 1/2) (hg : |γ| ≤ 1) (hp : u ≤ p) (hq : 0 < q) (hq' : q ≤ 1)
    (hab : t*q < (1-t)*p) (hpq : p*q = u*(1-u)) :
    γ^2*(t*q)*(log (1/t) - log (1/u) - 2*t) ≤
        gain ((1-t)*p) (t*q) (coherence t u γ ^ 2) := by
  have hu0 := ht.trans htu
  have hm : 0 < 1-t := by linarith
  have hm' : 0 < 1-u := by linarith
  have hp0 := hu0.trans_le hp
  have hz : coherence t u γ ^ 2 = γ^2*(((1-t)*p)*(t*q)) := by
    rw [coherence,mul_pow,sq_sqrt (by positivity)]
    rw [show (1-t)*p*(t*q) = t*(1-t)*(p*q) by ring, hpq]
    ring
  rw [hz]
  refine le_trans ?_ (block_lower (mul_pos ht hq) hab hg)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [one_div,one_div,log_inv,log_inv,log_mul hm.ne' hp0.ne',log_mul ht.ne' hq.ne']
  linarith only [log_le_log hu0 hp, log_nonpos hq.le hq', log_one_sub_lower ht (by linarith)]

/-- Two blocks contribute complementary weights u and 1-u.
No parameter depends on the number of pairs. -/
theorem pair_lower_nats {t u γ : ℝ} (ht : 0 < t) (htu : t < u) (hu : u < 1/2)
    (hg : |γ| ≤ 1) :
    γ^2*t*(log (1/t) - log (1/u) - 2*t) ≤ log 2 * pairInfo t u γ := by
  have hu0 := ht.trans htu
  have h0 := paired_block_lower (p := 1-u) (q := u) ht htu hu hg
    (by linarith) hu0 (by linarith) (by linarith) (by ring)
  have h1 := paired_block_lower (p := u) (q := 1-u) ht htu hu hg
    le_rfl (by linarith) (by linarith) (by linarith) rfl
  rw [pairInfo_eq, mul_div_cancel₀ _ ln2_pos.ne']
  linarith only [h0,h1]

/-- The relative error in (11), defined without power notation. -/
def remainder (t u : ℝ) := (1 + log (1/u) + 2*t) / log (1/t)

private lemma log_inv_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    0 < log (1/x) := log_pos ((one_lt_div hx).mpr hx')

private lemma entropy_remainder {t u : ℝ} (ht : 0 < t) (htu : t < u)
    (hu : u < 1/2) :
    binEntropy t * (1-remainder t u) ≤ t*(log (1/t) - log (1/u) - 2*t) := by
  have ht1 : t < 1 := by linarith
  have hL := log_inv_pos ht ht1
  have hM := log_inv_pos (ht.trans htu) (show u < 1 by linarith)
  have he : 0 ≤ remainder t u := by unfold remainder; positivity
  have hh : binEntropy t = t * log (1/t) + negMulLog (1-t) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, one_div, log_inv, negMulLog_def]
    ring
  have hmin : t * log (1/t) ≤ binEntropy t := by
    rw [hh]
    exact le_add_of_nonneg_right (negMulLog_nonneg (by linarith) (by linarith))
  have hmax : binEntropy t ≤ t * log (1/t) + t := by
    rw [hh]
    linarith only [negMulLog_le_one_sub_self (show 0 ≤ 1-t by linarith)]
  have hprod : t * log (1/t) * remainder t u = t * (1 + log (1/u) + 2*t) := by
    rw [remainder,mul_assoc,mul_div_cancel₀ _ hL.ne']
  -- Subtract two inequalities, so the sign of 1-remainder never matters.
  linarith only [hmax,hprod,mul_le_mul_of_nonneg_right hmin he]

/-- Equation (11) for the actual two-block spectrum in bits, uniformly
for 0 < t < u < 1/2 and all noise means, including deterministic noise. -/
theorem pair_lower {t u γ : ℝ} (ht : 0 < t) (htu : t < u) (hu : u < 1/2)
    (hg : |γ| ≤ 1) :
    γ^2 * bitH t * (1 - remainder t u) ≤ pairInfo t u γ := by
  apply (mul_le_mul_iff_right₀ ln2_pos).mp
  refine le_trans ?_ (pair_lower_nats ht htu hu hg)
  rw [bitH,← mul_assoc (log 2), mul_left_comm (log 2), mul_div_cancel₀ _ ln2_pos.ne',
      mul_assoc (γ^2), mul_assoc (γ^2) t]
  exact mul_le_mul_of_nonneg_left (entropy_remainder ht htu hu) (sq_nonneg γ)

/-- A uniform, elementary bound on the error for the powers used in Q4. -/
theorem power_remainder {u : ℝ} (hu : 0 < u) (hu' : u < 1/2)
    {ℓ : ℕ} (hl : 2 ≤ ℓ) :
    0 < u^ℓ ∧ u^ℓ < u ∧ 0 < remainder (u^ℓ) u ∧ remainder (u^ℓ) u < 5/(ℓ : ℝ) := by
  have hu1 : u < 1 := by linarith
  have ht := pow_pos hu ℓ
  have htu := (pow_le_pow_of_le_one hu.le hu1.le hl).trans_lt (show u^2 < u by nlinarith)
  have hℓ : 0 < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hm : 1/2 < log (1/u) := by
    rw [one_div u,log_inv]
    linarith [log_le_sub_one_of_pos hu]
  have hm0 : 0 < log (1/u) := by linarith
  have hpow : log (1/u^ℓ) = (ℓ:ℝ) * log (1/u) := by
    rw [one_div,one_div,log_inv,log_inv,log_pow,mul_neg]
  rw [remainder,hpow]
  refine ⟨ht,htu,by positivity,?_⟩
  rw [div_lt_div_iff₀ (by positivity) hℓ]
  linarith only [mul_lt_mul_of_pos_right
    (show 1 + log (1/u) + 2*u^ℓ < 5*log (1/u) by linarith) hℓ]

/-- A sufficient integer choice. For rational inputs this uses a rational ceiling. -/
def exponent (θ β : ℝ) : ℕ := 2 + ⌈160 / (θ * β)⌉₊

lemma exponent_bound {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) :
    2 ≤ exponent θ β ∧ 5 / (exponent θ β : ℝ) < θ * β / 32 := by
  have hl : 2 ≤ exponent θ β := Nat.le_add_right _ _
  have hl' : 0 < (exponent θ β : ℝ) := by
    exact_mod_cast (show 0 < exponent θ β by omega)
  have h : 160 / (θ * β) < (exponent θ β : ℝ) := by
    rw [exponent,Nat.cast_add,Nat.cast_ofNat]
    linarith only [Nat.le_ceil (160 / (θ * β))]
  refine ⟨hl,?_⟩
  rw [div_lt_div_iff₀ hl' (by norm_num : (0:ℝ) < 32)]
  linarith only [(div_lt_iff₀ (mul_pos hθ hβ)).mp h]

/-- Q13 for every admissible weak signal u. Exponent and remainder are uniform
in the correlation, the input law, and the number of repeated signal pairs. -/
theorem effective_pair {θ β u : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hu : 0 < u) (hu' : u < 1/2) :
    let ℓ := exponent θ β
    let t := u^ℓ
    2 ≤ ℓ ∧ 0 < t ∧ t < u ∧ 0 < remainder t u ∧ remainder t u < θ*β/32 ∧
    ∀ γ : ℝ, |γ| ≤ 1 → γ^2 * bitH t * (1-θ*β/32) ≤ pairInfo t u γ := by
  obtain ⟨hl,hl'⟩ := exponent_bound hθ hβ
  obtain ⟨ht,htu,he,he'⟩ := power_remainder hu hu' hl
  have hsmall := he'.trans hl'
  refine ⟨hl,ht,htu,he,hsmall,?_⟩
  intro γ hg
  refine le_trans ?_ (pair_lower ht htu hu' hg)
  have hh := binEntropy_pos ht (htu.trans (by linarith))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hsmall.le 1)
    (mul_nonneg (sq_nonneg γ) (div_pos hh ln2_pos).le)

/-- Q4 and Q18 use x = 2^(-j), γ = x^32, β = x^65.
Compute the exponent entirely with rational arithmetic. -/
def dyadicExponent (θ : ℚ) (j : ℕ) : ℕ := 2 + ⌈160 / (θ * ((1/2 : ℚ)^j)^65)⌉₊

theorem dyadic_pair {θ : ℚ} (hθ : 0 < θ) {j : ℕ} (hj : 1 ≤ j) :
    let x := (1/2 : ℝ)^j
    let γ := x^32
    let β := x^65
    let u := γ^12
    let ℓ := dyadicExponent θ j
    let t := u^ℓ
    2 ≤ ℓ ∧ 0 < t ∧ t < u ∧ u < 1/2 ∧ 0 < remainder t u ∧
    remainder t u < (θ : ℝ)*β/32 ∧
    γ^2 * bitH t * (1-(θ : ℝ)*β/32) ≤ pairInfo t u γ := by
  let x := (1/2 : ℝ)^j
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1/2 := by
    simpa [x] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hj
  have hg : 0 < x^32 := by positivity
  have hg' : x^32 ≤ 1/2 := by
    have h := pow_le_pow_of_le_one hx.le (by linarith) (show 1 ≤ 32 by decide)
    exact (by simpa only [pow_one] using h : x^32 ≤ x).trans hx'
  have hu : 0 < (x^32)^12 := by positivity
  have hu' : (x^32)^12 < 1/2 := by
    have h := pow_le_pow_of_le_one hg.le (by linarith) (show 2 ≤ 12 by decide)
    exact h.trans_lt (by nlinarith)
  have he : dyadicExponent θ j = exponent (θ : ℝ) (x^65) := by
    unfold dyadicExponent exponent
    congr 1
    apply Nat.ceil_congr
    intro n
    rw [← Rat.cast_le (K := ℝ)]
    norm_num [x]
  obtain ⟨hℓ,ht,htu,he0,he',hmi⟩ := effective_pair (θ := (θ : ℝ)) (β := x^65)
    (by exact_mod_cast hθ) (by positivity) hu hu'
  dsimp only
  rw [he]
  exact ⟨hℓ,ht,htu,hu',he0,he',hmi (x^32) (by rw [abs_of_pos hg]; linarith)⟩

/-! ### Matrix entry and determinant checks -/

def ket (t x : ℝ) (i : Fin 2) := if i = 0 then √(1-t) else x * √t

/-- Mixture for a sign with mean x. -/
def singleDensity (t x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    ((1+x)/2) * (ket t 1 i * ket t 1 j) + ((1-x)/2) * (ket t (-1) i * ket t (-1) j)

def block (a b z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,z;z,b]

private lemma block_det (a b z x : ℝ) :
    (block a b z - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
    (hi a b (z^2) - x) * (lo a b (z^2) - x) := by
  rw [block_characteristic,Matrix.det_fin_two]
  simp [block,sq]

lemma single_entries {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    singleDensity t x = block (1-t) t (x * √(t*(1-t))) := by
  have ht0 := sub_nonneg.mpr ht'
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  all_goals simp [singleDensity,block,ket,sqrt_mul ht]
  all_goals ring_nf
  all_goals simp [sq_sqrt ht,sq_sqrt ht0]

theorem single_characteristic {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : ℝ) :
    (singleDensity t x - y • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (hi (1-t) t ((x * √(t*(1-t)))^2) - y) * (lo (1-t) t ((x * √(t*(1-t)))^2) - y) := by
  rw [single_entries ht ht', block_det]

/-- Tensor product of two real signal kets with signs x and x*b. -/
def productKet (t u x b : ℝ) (i : Fin 2 × Fin 2) := ket t x i.1 * ket u (x*b) i.2

/-- Average the outer product over the fair sign x and independent noise b
with mean γ. Both signs are summed explicitly. -/
def pairDensity (t u γ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i j =>
    let term := fun x b => productKet t u x b i * productKet t u x b j
    (1+γ)/4 * (term 1 1 + term (-1) 1) + (1-γ)/4 * (term 1 (-1) + term (-1) (-1))

/-- Columns of the orthogonal change of basis ordered 00, 11, 01, 10. -/
def parity : (Fin 2 ⊕ Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun := Sum.elim (fun i => (i,i)) (fun i => (i,1-i))
  invFun := fun p => if p.1 = p.2 then Sum.inl p.1 else Sum.inr p.1
  left_inv := by decide
  right_inv := by decide

theorem pair_entries {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (γ : ℝ) :
    (pairDensity t u γ).submatrix parity parity =
      Matrix.fromBlocks (block ((1-t)*(1-u)) (t*u) (coherence t u γ)) 0 0
        (block ((1-t)*u) (t*(1-u)) (coherence t u γ)) := by
  have ht0 := sub_nonneg.mpr ht'
  have hu0 := sub_nonneg.mpr hu'
  have hz : coherence t u γ = γ * (√t * √(1-t) * √u * √(1-u)) := by
    rw [coherence,sqrt_mul' _ hu0,sqrt_mul' _ hu,sqrt_mul ht]
  rw [hz]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> fin_cases i <;> fin_cases j
  all_goals simp [pairDensity,productKet,parity,block,ket]
  all_goals ring_nf
  all_goals simp only [sq_sqrt ht,sq_sqrt ht0,sq_sqrt hu,sq_sqrt hu0]
  all_goals ring

/-- The two partial traces used in pairInfo, computed before reordering. -/
theorem pair_marginals {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (γ : ℝ) :
    (∀ i j, ∑ k, pairDensity t u γ (i,k) (j,k) = block (1-t) t 0 i j) ∧
    (∀ i j, ∑ k, pairDensity t u γ (k,i) (k,j) = block (1-u) u 0 i j) := by
  have ht0 := sub_nonneg.mpr ht'
  have hu0 := sub_nonneg.mpr hu'
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j
  all_goals simp [Fin.sum_univ_two,pairDensity,productKet,block,ket]
  all_goals ring_nf
  all_goals simp only [sq_sqrt ht,sq_sqrt ht0,sq_sqrt hu,sq_sqrt hu0]
  all_goals ring

private lemma split_det (A B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    (Matrix.fromBlocks A 0 0 B - x • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)).det =
      (A - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det * (B - x • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [smul_zero,neg_zero,add_zero,Matrix.det_fromBlocks_zero₂₁,sub_eq_add_neg]

/-- Evaluate the determinant directly on the average of the four real
rank-one signal states. This identifies the spectrum used in pairH. -/
theorem pair_characteristic {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (γ x : ℝ) :
    let r := coherence t u γ ^ 2
    (pairDensity t u γ - x • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).det =
      (hi ((1-t)*(1-u)) (t*u) r - x) * (lo ((1-t)*(1-u)) (t*u) r - x) *
      ((hi ((1-t)*u) (t*(1-u)) r - x) * (lo ((1-t)*u) (t*(1-u)) r - x)) := by
  dsimp only
  rw [← Matrix.det_submatrix_equiv_self parity]
  simp only [Matrix.submatrix_sub, Pi.sub_apply, Matrix.submatrix_smul, Pi.smul_apply,
    Matrix.submatrix_one_equiv,pair_entries ht ht' hu hu',split_det,block_det]

#print axioms single_characteristic
#print axioms pair_characteristic
#print axioms pair_marginals

#print axioms block_characteristic
#print axioms gain_convex
#print axioms gain_tangent
#print axioms single_average
#print axioms pair_lower
#print axioms effective_pair
#print axioms dyadic_pair

end QGapSignals

