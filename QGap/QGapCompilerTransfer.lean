import QGapCompilerRational
import QGapSmall

/-! Transfer to a strictly positive, rational real-and-imaginary
Choi matrix in the same dimensions. With the stated integral
resolution the regularized value changes by less than one bit. -/
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QGapCompiler.Rational

def tolerance (d : ℕ) := 1 / (32*(d:ℝ))^2
def budget (n d : ℕ) : ℕ := n^2 * (2+n) * (32*d)^2

lemma small_cost {d : ℕ} (hd : 0 < d) :
    continuityCost d (tolerance d) < 1 := by
  let v := tolerance d
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hv : 0 < v := by unfold v tolerance; positivity
  have h0 : v * d ≤ 1/1024 := by
    unfold v tolerance
    field_simp
    linarith
  have hv' : v ≤ 1/1024 := (le_mul_of_one_le_right hv.le hd').trans h0
  have hl : bits (Real.log d) ≤ 2*d := by
    rw [bits, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (d:ℝ))
    linarith only [h, mul_le_mul_of_nonneg_left log2_half (Nat.cast_nonneg (α := ℝ) d)]
  let p := v/(1+v)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ v := div_le_self hv.le (le_add_of_nonneg_right hv.le)
  have hh : QGapSignals.bitH p ≤ 1/16 := by
    have he : QGapSignals.bitH p = QGap.Resampling.bitH p := by
      rw [QGapSignals.bitH, QGap.Resampling.bitH,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      ring
    have hs : Real.sqrt p ≤ 1/32 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hp',hv']⟩
    rw [he]
    linarith only [hs, QGap.Small.bitH_bound hp (by linarith only [hp',hv'])]
  change 2 * (2*v * bits (Real.log d) + (1+v)*QGapSignals.bitH p) < 1
  linarith only [h0,hv',mul_le_mul_of_nonneg_left hl hv.le,
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+v)]

variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] {M : Choi A B}

def approx (M : Choi A B) (b : B) :=
  regular M b (budget (Fintype.card (A × B)) (Fintype.card B))

lemma budget_pos (A B : Type*) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    0 < budget (Fintype.card (A × B)) (Fintype.card B) := by
  unfold budget
  positivity

lemma approx_channel (h : Channel M) (b : B) : Channel (approx M b) :=
  regular_channel h b (budget_pos A B)

lemma approx_distance (h : Channel M) (b : B) :
    distance h (approx_channel h b) ≤ tolerance (Fintype.card B) := by
  refine (regular_error h b (budget_pos A B)).trans_eq ?_
  unfold budget tolerance
  push_cast
  field_simp

/-- Uniform in the full original channel. The proof of the bound
requires no information about zero eigenvalues or any optimal code. -/
theorem transfer (h : Channel M) (b : B) :
    (approx M b).PosDef ∧ (∀ i j, Pair (approx M b i j)) ∧
    Channel (approx M b) ∧ |regularized (approx M b) - regularized M| < 1 := by
  refine ⟨regular_pd h b (budget_pos A B),rational _ _ _,approx_channel h b,?_⟩
  have hv : 0 < tolerance (Fintype.card B) := by unfold tolerance; positivity
  exact (q19_regularized h (approx_channel h b) hv
    ((approx_distance h b).trans (by linarith))).trans_lt (small_cost Fintype.card_pos)

#print axioms approx_distance
#print axioms transfer
end QGapCompiler.Rational
