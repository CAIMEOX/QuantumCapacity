import QGapSmallSignal
import QGapHash

/-!
# An explicit integer packing size for (12), (13) and (15)

At t = 2^(-r) we have r t ≤ h(t) ≤ (r+2) t in bits. Hence replacing
h(t) by r t costs less than one percent and makes the entire lower bound
on the separation rational. The hash loss is bounded at an explicit H by
applying log s ≤ s-1 at the reciprocal of the squared hash bound.
-/

open Real QGapHash QGap.Resampling
namespace QGap.Small.Plan
variable (a : Plan)

def width : ℕ := a.j * 32 * 12 * a.length
def lower : ℚ := a.θ * (a.t^2 * (a.width*a.t)) * a.base^129
def packing : ℕ := ⌈64/a.lower + 4*(128/a.lower)^2 / (a.base^32)^6⌉₊ + 1
def rationalGap (H : ℕ) : ℚ := a.lower * (H*a.d : ℚ)

noncomputable section

def gap (H : ℕ) := a.price * (H*a.d : ℝ)
def v (H : ℕ) := bound (Fin (H*a.d)) (Fin (a.hash H)) a.u (γ a.x)
def winter (H : ℕ) := 2*a.v H*a.hash H +
  (1+a.v H)*QGapSignals.bitH (a.v H / (1+a.v H))

theorem width_min : (200:ℝ) ≤ a.width := by
  have h : 64*32*12*2 ≤ a.width := Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a.j_ok)) a.pair.1
  exact_mod_cast ((by decide : 200 ≤ 64*32*12*2).trans h)

theorem log_t : log (1/(a.t:ℝ)) = a.width * log 2 := by
  rw [t,Rat.cast_pow,u_eq,γ,x_eq,one_div,log_inv,log_pow,log_pow,log_pow,log_pow,
    one_div,log_inv,width]
  push_cast
  ring

theorem entropy_range :
    (a.width:ℝ)*a.t ≤ a.h ∧ a.h ≤ (101/100)*((a.width:ℝ)*a.t) := by
  have ht := a.pair.2.1
  have ht' := a.pair.2.2.1.trans a.pair.2.2.2.1
  have he : binEntropy a.t = (a.t:ℝ) * log (1/(a.t:ℝ)) + negMulLog (1-a.t) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,one_div,log_inv,negMulLog_def]
    ring
  rw [a.log_t] at he
  have hp : 0 ≤ 1 - (a.t:ℝ) := by linarith
  have h₀ := negMulLog_nonneg hp (show 1-(a.t:ℝ) ≤ 1 by linarith)
  have h₁ := negMulLog_le_one_sub_self hp
  have hh : 100 ≤ (a.width:ℝ)*log 2 := by
    linarith only [mul_le_mul a.width_min (show 1/2 ≤ log 2 by linarith [log_two_gt_d9])
      (by norm_num) (Nat.cast_nonneg _)]
  rw [h,QGapSignals.bitH,le_div_iff₀ ln2,div_le_iff₀ ln2]
  constructor
  · linarith only [he,h₀]
  · linarith only [he,h₁,mul_le_mul_of_nonneg_left hh ht.le]

theorem lower_eq : (a.lower:ℝ) =
    a.θ * (a.τ * ((a.width:ℝ)*a.t)) * B a.x := by
  rw [lower,τ,B_eq,x]
  push_cast
  rfl

theorem lower_pos : (0:ℝ) < a.lower := by
  have hw : (0:ℝ) < a.width := by linarith only [a.width_min]
  have ht := a.pair.2.1
  have hθ := a.θ_ok.1
  have hx := a.tiny.pos
  have hτ := a.τ_bounds.1
  rw [a.lower_eq,B_eq]
  positivity

theorem price_bounds : (a.lower:ℝ) ≤ a.price ∧ a.price ≤ (101/100)*(a.lower:ℝ) := by
  rw [lower_eq,price]
  have hb : 0 ≤ B a.x := by rw [B_eq]; exact (pow_pos a.tiny.pos _).le
  have hθ := a.θ_ok.1.le
  have hτ := a.τ_bounds.1.le
  refine ⟨mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a.entropy_range.1 hτ) hθ) hb,?_⟩
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a.entropy_range.2 hτ) hθ) hb
  linarith only [he]

theorem lower_le : (a.lower:ℝ) ≤ 1 := by
  have hB : B a.x ≤ 1 := by rw [B_eq]; exact pow_le_one₀ a.tiny.pos.le a.tiny.unit
  have hh := a.cost_le.trans (pow_le_one₀ a.tiny.hγ.le (by nlinarith only [a.tiny.hsmall]))
  have hn := mul_nonneg a.τ_bounds.1.le a.h_bounds.1.le
  have hb : 0 ≤ B a.x := by rw [B_eq]; exact (pow_pos a.tiny.pos _).le
  apply a.price_bounds.1.trans
  exact (mul_le_of_le_one_left hb ((mul_le_of_le_one_left hn a.θ_ok.2.le).trans hh)).trans hB

theorem packed {H : ℕ} (hH : a.packing ≤ H) :
    64 < (a.rationalGap H:ℝ) ∧ 4*(128/(a.lower:ℝ))^2 < (γ a.x)^6*(H*a.d:ℝ) := by
  have ha : 64/a.lower + 4*(128/a.lower)^2/(a.base^32)^6 < (H:ℚ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hH)
  have hb : (64:ℝ)/a.lower + 4*(128/(a.lower:ℝ))^2/(γ a.x)^6 < (H:ℝ) := by
    unfold γ x
    exact_mod_cast ha
  have hc := hb.trans_le (le_mul_of_one_le_right (Nat.cast_nonneg H)
    (show (1:ℝ) ≤ a.d by exact_mod_cast a.hd))
  have hx := a.lower_pos
  have hg := a.tiny.hγ
  rw [rationalGap]
  push_cast
  constructor
  · rw [mul_comm,← div_lt_iff₀ hx]
    exact (le_add_of_nonneg_right (by positivity)).trans_lt hc
  · rw [mul_comm ((γ a.x)^6),← div_lt_iff₀ (by positivity : 0 < (γ a.x)^6)]
    exact (le_add_of_nonneg_left (by positivity)).trans_lt hc

theorem gap_bounds (H : ℕ) :
    (a.rationalGap H:ℝ) ≤ a.gap H ∧ a.gap H ≤ (101/100)*(a.rationalGap H:ℝ) := by
  rw [gap,rationalGap]
  push_cast
  rw [← mul_assoc (101/100:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_right a.price_bounds.1 (by positivity),
    mul_le_mul_of_nonneg_right a.price_bounds.2 (by positivity)⟩

theorem hash_size {H : ℕ} (hH : a.packing ≤ H) :
    1 ≤ (γ a.x)^6*(H*a.d:ℝ) := by
  have ht : 1 ≤ 128/(a.lower:ℝ) := (one_le_div a.lower_pos).mpr
    (a.lower_le.trans (by norm_num))
  exact (show 1 ≤ 4*(128/(a.lower:ℝ))^2 from by
    linarith only [one_le_pow₀ ht (n := 2)]).trans (a.packed hH).2.le

private theorem log_b0 :
    log (b0 a.u (γ a.x)) ≤ 2*(γ a.x)^2*(γ a.x)^6 := by
  have hu := a.pair.2.1.trans a.pair.2.2.1
  have hs : √((a.u:ℝ)*(1-a.u)) ≤ (γ a.x)^6 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [← pow_mul,show 6*2 = 12 from rfl,← a.u_eq]
    linarith only [sq_nonneg (a.u:ℝ)]
  rw [b0]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(γ a.x)^2 by positivity)]

theorem log_v_squared (H : ℕ) :
    log ((a.v H)^2) ≤ -((γ a.x)^6*(H*a.d:ℝ))/4 := by
  have hb : 0 < b0 a.u (γ a.x) := by unfold b0; positivity
  have hp : 0 < (2:ℝ)^a.hash H / 2^(H*a.d) * b0 a.u (γ a.x)^(H*a.d) := by positivity
  simp only [v,bound,Fintype.card_fin]
  rw [sq_sqrt hp.le,log_mul (by positivity) (by positivity),log_div (by positivity)
    (by positivity),log_pow,log_pow,log_pow,Nat.cast_mul]
  have h1 := mul_le_mul_of_nonneg_right (a.hash_upper H) ln2.le
  have h2 := mul_le_mul_of_nonneg_left a.log_b0 (show 0 ≤ (H*a.d:ℝ) by positivity)
  have hc : 2*(γ a.x)^2 + 1/4 ≤ log 2 := by linarith only [a.tiny.hsmall,log_two_gt_d9]
  have h3 := mul_le_mul_of_nonneg_left hc (show 0 ≤ (γ a.x)^6*(H*a.d:ℝ) by positivity)
  linarith only [h1,h2,h3]

/-- A rational packing threshold suffices. This avoids waiting for a
numerical test of an exponentially small eigenvalue to terminate. -/
theorem v_small {H : ℕ} (hH : a.packing ≤ H) : a.v H < a.lower / (128:ℝ) := by
  have hv : 0 < a.v H := bound_pos ..
  have hl := log_le_sub_one_of_pos (inv_pos.mpr (pow_pos hv 2))
  rw [log_inv] at hl
  have hu : (128/(a.lower:ℝ))^2 < ((a.v H)^2)⁻¹ := by
    linarith only [hl,a.log_v_squared H,(a.packed hH).2]
  rw [← inv_pow] at hu
  have hx := a.lower_pos
  have he : 128/(a.lower:ℝ) < (a.v H)⁻¹ :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hu
  rw [← one_div,div_lt_div_iff₀ hx hv] at he
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<128)]
  linarith only [he]

theorem winter_small {H : ℕ} (hH : a.packing ≤ H) :
    a.v H < 1/2 ∧ a.winter H < a.gap H/16 := by
  have hv : 0 < a.v H := bound_pos ..
  have hx := a.v_small hH
  have hu : a.v H < 1/2 := by linarith only [hx,a.lower_le]
  have hh : QGapSignals.bitH (a.v H / (1+a.v H)) ≤ 1 :=
    (div_le_one ln2).mpr binEntropy_le_log_two
  have hw := mul_le_of_le_one_right (show 0 ≤ 1+a.v H by positivity) hh
  have hn : (a.hash H : ℝ) ≤ H*a.d := (a.hash_upper H).trans
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity)))
  have hm := mul_le_mul hx.le hn (Nat.cast_nonneg _) (hv.trans hx).le
  have hs : 64 < (a.lower:ℝ)*(H*a.d:ℝ) := by
    simpa only [rationalGap,Rat.cast_mul,Rat.cast_natCast] using (a.packed hH).1
  have hg : (a.lower:ℝ)*(H*a.d:ℝ) ≤ a.gap H := by
    simpa only [rationalGap,Rat.cast_mul,Rat.cast_natCast] using (a.gap_bounds H).1
  refine ⟨hu,?_⟩
  rw [winter]
  linarith only [hu,hw,hm,hs,hg]

/-- A finite hash matrix with the verified loss budget. -/
theorem packed_hash {H : ℕ} (hH : a.packing ≤ H) :
    ∃ M : Code (Fin (H*a.d)) (Fin (a.hash H)),
      certificate a.u (γ a.x) M < (a.v H)^2 ∧ cost a.u (γ a.x) M < a.v H ∧
        a.v H < 1/2 ∧ a.winter H < a.gap H / 16 := by
  obtain ⟨M,h1,h2⟩ := exists_certificate (Fin (H*a.d)) (Fin (a.hash H))
    (a.pair.2.1.trans a.pair.2.2.1) (a.pair.2.2.2.1.trans (by norm_num)) (γ a.x)
  exact ⟨M,h1,h2,a.winter_small hH⟩

#print axioms gap_bounds
#print axioms packed_hash

end
end QGap.Small.Plan
