import QGapSmall
import QGapSignals
import QGapFlagBridgeScore

/-!
# Parameters for the original weak signal and the score threshold

The test length and rejection gap determine k. Only then is Δ needed.
The exponent below is exactly the rational exponent used in Q6. Rates,
errors, and the hash length per physical call do not depend on the number
of calls or on the input distribution.
-/

open Real QGap.FlagBridge QGap.Resampling
namespace QGap.Small

structure Plan where
  d : ℕ
  L : ℕ
  W : ℕ
  g : ℚ
  Δ : ℚ
  hd : 0 < d
  hg : 0 < g
  hΔ : 0 < Δ

namespace Plan
variable (a : Plan)

def k : ℕ := bits a.L a.g
def θ : ℚ := slack a.d a.W a.g a.Δ
def j : ℕ := 2 * halfIndex a.d a.L a.g a.θ
def base : ℚ := chooseX a.d a.L a.W a.g a.Δ
def u : ℚ := (a.base^32)^12
def length : ℕ := QGapSignals.dyadicExponent a.θ a.j
def t : ℚ := a.u^a.length
def hash (H : ℕ) := ⌊(1 - (a.base^32)^6) * (H*a.d : ℚ)⌋₊

noncomputable section
def x : ℝ := a.base
def τ : ℝ := (a.t : ℝ)^2
def h : ℝ := QGapSignals.bitH a.t
def price : ℝ := a.θ * (a.τ*a.h) * B a.x

theorem k_pos : 0 < a.k := (bits_ok a.L a.hg).1

theorem θ_ok : (a.θ : ℝ) ∈ Set.Ioo 0 1 := (slack_ok a.d a.W a.hg a.hΔ).1

theorem θ_pos : 0 < a.θ := by exact_mod_cast a.θ_ok.1

theorem j_ok : 64 ≤ a.j := (halfIndex_ok a.d a.L a.hg a.θ_pos).1

theorem tiny : Tiny a.x := (halfIndex_ok a.d a.L a.hg a.θ_pos).2.1

theorem x_eq : a.x = (1/2:ℝ)^a.j := by
  change (↑(1 / 2^a.j : ℚ) : ℝ) = _
  push_cast
  rw [one_div_pow]

theorem u_eq : (a.u : ℝ) = (γ a.x)^12 := by
  unfold u γ x
  push_cast
  rfl

theorem pair :
    2 ≤ a.length ∧ 0 < (a.t:ℝ) ∧ (a.t:ℝ) < (a.u:ℝ) ∧ (a.u:ℝ) < 1/2 ∧
    0 < QGapSignals.remainder a.t a.u ∧
    QGapSignals.remainder a.t a.u < (a.θ:ℝ)*β a.x/32 ∧
    (γ a.x)^2 * a.h * (1-(a.θ:ℝ)*β a.x/32) ≤ QGapSignals.pairInfo a.t a.u (γ a.x) := by
  have hj : 1 ≤ a.j := (by decide : 1 ≤ 64).trans a.j_ok
  have H := QGapSignals.dyadic_pair a.θ_pos hj
  unfold h t
  rw [Rat.cast_pow,u_eq,x_eq]
  exact H

theorem τ_bounds : 0 < a.τ ∧ a.τ ≤ (γ a.x)^6 := by
  have ht := a.pair.2.1
  have hu := a.pair.2.2.1
  rw [a.u_eq] at hu
  have hg : γ a.x ≤ 1 := by nlinarith only [a.tiny.hsmall]
  rw [τ]
  refine ⟨by positivity,(pow_le_pow_left₀ ht.le hu.le 2).trans ?_⟩
  rw [← pow_mul]
  exact pow_le_pow_of_le_one a.tiny.hγ.le hg (by decide)

theorem h_bounds : 0 < a.h ∧ a.h ≤ 1 := by
  have hh : (a.t:ℝ) < 1 := a.pair.2.2.1.trans (a.pair.2.2.2.1.trans (by norm_num))
  exact ⟨div_pos (binEntropy_pos a.pair.2.1 hh) ln2,
    (div_le_one ln2).mpr binEntropy_le_log_two⟩

theorem cost_le : a.τ * a.h ≤ (γ a.x)^6 :=
  (mul_le_of_le_one_right a.τ_bounds.1.le a.h_bounds.2).trans a.τ_bounds.2

theorem price_pos : 0 < a.price :=
  mul_pos (mul_pos a.θ_ok.1 (mul_pos a.τ_bounds.1 a.h_bounds.1))
    ((B_eq a.x).symm ▸ pow_pos a.tiny.pos 129)

theorem rejection :
    (a.d:ℝ)*a.W*Readback.Tags.tagError a.θ (B a.x) (remainder a.x) (weightedError a.x)
        (biasError a.x) a.Δ +
      a.L*(1/(2:ℝ)^a.k + √(log 2 * (a.d * (2*a.τ*a.h + 2*a.τ + 4*ρ a.x)))) <
      (a.g:ℝ)/2 := by
  obtain ⟨_,_,hs,hm⟩ := halfIndex_ok a.d a.L a.hg a.θ_pos
  exact a.tiny.rejection_half (by exact_mod_cast a.hd) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast a.hΔ) (bits_ok a.L a.hg).2 (slack_ok a.d a.W a.hg a.hΔ).2 hs hm
    a.τ_bounds.2 a.cost_le

theorem hash_upper (H : ℕ) :
    (a.hash H : ℝ) ≤ (1 - (γ a.x)^6) * (H*a.d : ℝ) := by
  have hg : (γ a.x)^6 ≤ 1 :=
    pow_le_one₀ a.tiny.hγ.le (by nlinarith only [a.tiny.hsmall])
  have hh : (a.base^32)^6 ≤ 1 := by
    unfold γ x at hg
    exact_mod_cast hg
  have hv := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (H*a.d:ℚ) by positivity))
  unfold γ x hash
  exact_mod_cast hv

theorem hash_lower (H : ℕ) :
    (1 - (γ a.x)^6) * (H*a.d : ℝ) < a.hash H + (1:ℝ) := by
  have hv := Nat.lt_floor_add_one ((1 - (a.base^32)^6) * (H*a.d : ℚ))
  unfold γ x hash
  exact_mod_cast hv

/-- (15) for the true integer hash length, uniformly in the block count n. -/
theorem hash_budget {H : ℕ} (hm : 1 ≤ (γ a.x)^6 * (H*a.d : ℝ)) (n : ℕ) :
    (1-δ a.x+2*a.τ*a.h+2*a.τ) * ((n:ℝ)*H*a.d) ≤ n*(a.hash H:ℝ) := by
  have hδ : δ a.x = 6*(γ a.x)^6 := by rw [δ]; ring
  have hv : 1-δ a.x+2*a.τ*a.h+2*a.τ ≤ 1-2*(γ a.x)^6 := by
    linarith only [a.cost_le,a.τ_bounds.2,hδ]
  rw [mul_assoc (n:ℝ),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hA := mul_le_mul_of_nonneg_right hv (show 0 ≤ (H*a.d:ℝ) by positivity)
  linarith only [a.hash_lower H,hm,hA]

end
end Plan
end QGap.Small

#print axioms QGap.Small.Plan.pair
#print axioms QGap.Small.Plan.rejection
#print axioms QGap.Small.Plan.hash_budget
