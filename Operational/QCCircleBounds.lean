import QuantumCapacity.Computability.Scalar
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Quantitative approximation of the phases in the input language.
We first reduce the integer modulo the order. Dividing the phase by eight
puts the Taylor argument in the closed unit ball. The two truncations
then have a common error bound independent of the order and exponent. -/
namespace QuantumCapacity.CircleApprox
open Filter Finset Complex
open scoped Topology

noncomputable section

def quarter (m : ℕ) : ℝ :=
  ∑ i ∈ range (2 * m), (-1 : ℝ) ^ i / (2 * i + 1)

private theorem quarter_bounds {m : ℕ} (hm : 0 < m) :
    |quarter m| ≤ 1 ∧ |quarter m - Real.pi / 4| ≤ 1 / (m : ℝ) := by
  let f (i : ℕ) : ℝ := (2 * (i : ℝ) + 1)⁻¹
  have ha : Antitone f := by
    intro i j hij
    dsimp [f]
    gcongr
  have ht : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * f i)
      atTop (𝓝 (Real.pi / 4)) := by
    simpa only [f, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four
  have hl : quarter m ≤ Real.pi / 4 := by
    simpa only [quarter, f, div_eq_mul_inv] using ha.alternating_series_le_tendsto ht m
  have hu := ha.tendsto_le_alternating_series ht m
  rw [sum_range_succ] at hu
  have hu' : Real.pi / 4 ≤ quarter m + 1 / (2 * ((2 * m : ℕ) : ℝ) + 1) := by
    simpa [quarter, f, div_eq_mul_inv] using hu
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 1 / (2 * ((2 * m : ℕ) : ℝ) + 1) ≤ 1 / (m : ℝ) := by
    gcongr
    push_cast
    linarith
  have ht' : 1 / (m : ℝ) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (m : ℝ))).2 (by linarith)
  constructor
  · rw [abs_le]
    constructor <;> linarith [Real.pi_le_four, Real.pi_pos]
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith

def ratio (d k : ℕ) : ℝ := (↑(k % (d+1)) : ℝ) / ↑(d+1 : ℕ)

private theorem ratio_bound (d k : ℕ) : |ratio d k| ≤ 1 := by
  unfold ratio
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (Nat.mod_lt k (Nat.succ_pos d)).le

private theorem phase (d k : ℕ) :
    ScalarCode.rootOfUnity d k = exp (I * ↑(ratio d k * (Real.pi / 4))) ^ 8 := by
  have h := ZMod.stdAddChar_coe (N := d+1) (↑(k % (d+1)) : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_mod] at h
  rw [ScalarCode.rootOfUnity, h, ← exp_nat_mul]
  congr 1
  unfold ratio
  push_cast
  ring

private theorem taylor_bound {z : ℂ} (hz : ‖z‖ ≤ 1) {m : ℕ} (hm : 0 < m) :
    ‖(∑ i ∈ range m, z ^ i / (i.factorial : ℂ)) - exp z‖ ≤ 2 / (m : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : ‖z‖ / (m.succ : ℝ) ≤ 1 / 2 := by
    rw [Nat.cast_succ, div_le_iff₀ (by positivity)]
    linarith
  rw [norm_sub_rev]
  calc
    _ ≤ ‖z‖ ^ m / (m.factorial : ℝ) * 2 := exp_bound' hx
    _ ≤ 1 / (m : ℝ) * 2 := by
      gcongr
      · exact pow_le_one₀ (norm_nonneg _) hz
      · exact Nat.self_le_factorial m
    _ = _ := by ring

private theorem exp_lipschitz (x y : ℝ) : ‖exp (I * x) - exp (I * y)‖ ≤ |x-y| := by
  have e : exp (I * x) - exp (I * y) = (exp (I * ↑(x-y)) - 1) * exp (I * y) := by
    rw [sub_mul, one_mul, ← exp_add, ← mul_add, ← ofReal_add, sub_add_cancel]
  rw [e, norm_mul, norm_exp_I_mul_ofReal, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def polynomial (z : ℂ) (m : ℕ) : ℂ := ∑ i ∈ range m, z ^ i / (i.factorial : ℂ)

def eighth (d k m : ℕ) : ℂ := polynomial (I * ↑(ratio d k * quarter m)) m

private theorem eighth_error (d k : ℕ) {m : ℕ} (hm : 0 < m) :
    ‖eighth d k m - exp (I * ↑(ratio d k * (Real.pi / 4)))‖ ≤ 3 / (m : ℝ) := by
  obtain ⟨hq,hq'⟩ := quarter_bounds hm
  have hr := ratio_bound d k
  have hz : ‖I * ↑(ratio d k * quarter m)‖ ≤ 1 := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans hq
  let x := ratio d k * quarter m
  let y := ratio d k * (Real.pi / 4)
  have hxy : |x-y| ≤ 1 / (m : ℝ) := by
    rw [show x-y = ratio d k * (quarter m - Real.pi / 4) by dsimp [x,y]; ring, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans hq'
  calc
    _ ≤ ‖eighth d k m - exp (I * x)‖ + ‖exp (I * x) - exp (I * y)‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (eighth d k m - exp (I * x)) (exp (I * x) - exp (I * y))
    _ ≤ 2 / (m : ℝ) + 1 / (m : ℝ) :=
      add_le_add (taylor_bound hz hm) ((exp_lipschitz x y).trans hxy)
    _ = _ := by ring

private theorem square_error {z w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr : r ≤ 1)
    (h : ‖z - w‖ ≤ r) : ‖z ^ 2 - w ^ 2‖ ≤ 3 * r := by
  have hz := norm_le_norm_sub_add z w
  rw [sq_sub_sq, norm_mul]
  have hzw : ‖z + w‖ ≤ 3 := by linarith [norm_add_le z w]
  exact mul_le_mul hzw h (norm_nonneg _) (by norm_num)

def count (n : ℕ) : ℕ := 81 * (n + 1)

theorem estimate (d k n : ℕ) :
    ‖eighth d k (count n) ^ 8 - ScalarCode.rootOfUnity d k‖ ≤ 1 / ((n:ℝ)+1) := by
  rw [phase]
  let w := exp (I * ↑(ratio d k * (Real.pi / 4)))
  have hw : ‖w‖ = 1 := norm_exp_I_mul_ofReal _
  have hw₂ : ‖w ^ 2‖ = 1 := by rw [norm_pow, hw, one_pow]
  have hw₄ : ‖(w ^ 2) ^ 2‖ = 1 := by rw [norm_pow, hw₂, one_pow]
  have hm : 0 < count n := by unfold count; positivity
  let r := 3 / (count n : ℝ)
  have hr : r ≤ 1 / 27 := by
    dsimp [r, count]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have h₁ := square_error hw (show r ≤ 1 by linarith) (eighth_error d k hm)
  have h₂ := square_error hw₂ (show 3*r ≤ 1 by linarith) h₁
  have h₃ := square_error hw₄ (show 3*(3*r) ≤ 1 by linarith) h₂
  simp only [← pow_mul] at h₃
  refine h₃.trans_eq ?_
  dsimp [r, count]
  push_cast
  field_simp
  ring

end
end QuantumCapacity.CircleApprox
