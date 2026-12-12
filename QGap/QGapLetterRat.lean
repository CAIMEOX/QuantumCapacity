import QGapLetterRatEntropy

/-!
# A rational fee per physical letter

All calculations defining ratFee use only finite sums, integer powers
and rational arithmetic on the plan and the local representatives.
The estimate is uniform over every possible letter, including letters
that are never used by the honest distribution.
-/
open Finset QGap.Readback.Tags QGapSignals
open QGap.Small (Plan γ β)
namespace QGap.Letter

def ratFlag (u : ℚ) : ℚ := 1/2 + (1/16)*u
def ratRate (v : ℚ) : ℚ := 1/3 + ratFlag v / 3

def ratPrice (u v : ℚ) : ℚ :=
  1/4 + (1/16)*(1/2)*u + (1/16)*(1/3)*v/2 +
    ((1/16)^2*(1/3)/2)*(u^2+v^2)

def ratSlope (a : Plan) (u v : ℚ) : ℚ :=
  a.t^2 * (1 + a.base^65*ratFlag u - (a.base^32)^2*(ratRate v + a.base^65*ratPrice u v))

def ratSiteFee (a : Plan) (n : ℕ) (u v : ℚ) : ℚ :=
  (ratRate v - 1) * approxBits n a.u + ratSlope a u v * approxBits n a.t

lemma cast_rate (v : ℚ) : (ratRate v : ℝ) = meanRate v := by
  unfold ratRate ratFlag meanRate meanFlag
  push_cast
  rfl

lemma cast_slope (a : Plan) (u v : ℚ) : (ratSlope a u v : ℝ) =
    a.τ * (1 + β a.x*meanFlag u - (γ a.x)^2*(meanRate v + β a.x*price u v)) := by
  unfold ratSlope ratRate ratFlag ratPrice Plan.τ Plan.x γ β meanFlag meanRate price c
  unfold meanFlag
  push_cast
  rfl

lemma site_linear (a : Plan) (u v : ℚ) : siteFee a u v =
    ((ratRate v:ℝ) - 1) * bitH a.u + (ratSlope a u v:ℝ) * bitH a.t := by
  rw [cast_rate,cast_slope,siteFee]
  ring

lemma meanRate_unit {v : ℚ} (hv : v ∈ Set.Icc 0 1) : meanRate v ∈ Set.Icc (0:ℝ) 1 := by
  have h := QGap.FlagBridge.flag_range hv
  rw [meanRate,Set.mem_Icc]
  constructor <;> linarith

lemma price_unit {u v : ℚ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    price u v ∈ Set.Icc (0:ℝ) 1 := by
  have hu0 : (0:ℝ) ≤ u := by exact_mod_cast hu.1
  have hv0 : (0:ℝ) ≤ v := by exact_mod_cast hv.1
  have hu1 : (u:ℝ) ≤ 1 := by exact_mod_cast hu.2
  have hv1 : (v:ℝ) ≤ 1 := by exact_mod_cast hv.2
  rw [Set.mem_Icc,price,c]
  refine ⟨by positivity,?_⟩
  have hu2 : (u:ℝ)^2 ≤ 1 := pow_le_one₀ hu0 hu1
  have hv2 : (v:ℝ)^2 ≤ 1 := pow_le_one₀ hv0 hv1
  linarith only [hu1,hv1,hu2,hv2]

lemma slope_bound (a : Plan) {u v : ℚ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    |(ratSlope a u v:ℝ)| ≤ 2 := by
  have ht : a.τ ≤ 1 := a.τ_bounds.2.trans
    (pow_le_one₀ a.tiny.hγ.le (by nlinarith only [a.tiny.hsmall]))
  have hg : (γ a.x)^2 ≤ 1 := a.tiny.hsmall.trans (by norm_num)
  have hb : β a.x ≤ 1 := a.tiny.hβ.2.trans hg
  have hf := QGap.FlagBridge.flag_range hu
  have hf0 : 0 ≤ meanFlag u := by linarith
  have hr := meanRate_unit hv
  have hp := price_unit hu hv
  have ha : 1 + β a.x * meanFlag u ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by linarith only [mul_nonneg a.tiny.hβ.1 hf0],
      by linarith only [mul_le_of_le_one_left hf0 hb,hf.2]⟩
  have hb' : (γ a.x)^2 * (meanRate v + β a.x * price u v) ∈ Set.Icc (0:ℝ) 2 := by
    have h0 := add_nonneg hr.1 (mul_nonneg a.tiny.hβ.1 hp.1)
    refine ⟨mul_nonneg (sq_nonneg _) h0,(mul_le_of_le_one_left h0 hg).trans ?_⟩
    linarith only [hr.2,hp.2,mul_le_of_le_one_left hp.1 hb]
  rw [cast_slope,abs_mul,abs_of_pos a.τ_bounds.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) ht).trans
  exact abs_le.mpr ⟨by linarith only [ha.1,hb'.2],by linarith only [ha.2,hb'.1]⟩

theorem ratSiteFee_bound (a : Plan) {n : ℕ} (hn : 0 < n) {u v : ℚ}
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    |(ratSiteFee a n u v:ℝ) - siteFee a u v| ≤ 12/((n:ℝ)+1) := by
  obtain ⟨_,ht,htu,hu',_⟩ := a.pair
  have eu := bits_error hn (p := a.u) ⟨(ht.trans htu).le,by linarith⟩
  have et := bits_error hn (p := a.t) ⟨ht.le,by linarith⟩
  have hr := meanRate_unit hv
  have h0 : |(ratRate v:ℝ)-1| ≤ 1 := by
    rw [cast_rate]
    exact abs_le.mpr ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  rw [site_linear,ratSiteFee,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul h0 eu (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (slope_bound a hu hv) et (abs_nonneg _) (by norm_num)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

namespace Data
variable {X S G K Z : Type} [Fintype S] [Fintype G] (d : Data X S G K Z) (a : Plan)

def ratFeeAt (n : ℕ) (x : X) : ℚ :=
  ∑ i, ratSiteFee a n (d.u x i) (d.v x i)

def ratFee : X → ℚ := d.ratFeeAt a (128 * (Fintype.card (S × G) + 1))

theorem ratFeeAt_bound {n : ℕ} (hn : 0 < n) (x : X) :
    |(d.ratFeeAt a n x : ℝ) - d.fee a x| ≤
      (Fintype.card (S × G):ℝ) * (12 / ((n:ℝ)+1)) := by
  rw [ratFeeAt,fee,Rat.cast_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h := sum_le_sum (s := (univ : Finset (S × G))) fun i _ =>
    ratSiteFee_bound a hn (d.u_mem x i) (d.v_mem x i)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using h

theorem ratFee_bound (x : X) : |(d.ratFee a x : ℝ) - d.fee a x| ≤ 1 := by
  unfold ratFee
  apply (d.ratFeeAt_bound a (by positivity) x).trans
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  linarith [(Nat.cast_nonneg (Fintype.card (S × G)) : (0:ℝ) ≤ _)]

#print axioms ratFeeAt_bound
#print axioms ratFee_bound
end Data
end QGap.Letter
