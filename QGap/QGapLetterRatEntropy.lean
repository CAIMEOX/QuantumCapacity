import QGapLetterCharge

/-!
# Uniform rational approximations to binary entropy

Truncate the logarithm after n terms, multiplying by the probability
before bounding the error. The resulting tail bound is uniform even
at arbitrarily small probabilities. This also bounds the denominator
by evaluating the same polynomial at the fair coin.
-/
open Finset Real QGapSignals
namespace QGap.Letter

def approxTerm (n : ℕ) (p : ℚ) : ℚ :=
  p * ∑ i ∈ range n, (1-p)^(i+1) / ((i:ℚ)+1)

def approxNats (n : ℕ) (p : ℚ) : ℚ := approxTerm n p + approxTerm n (1-p)

def approxBits (n : ℕ) (p : ℚ) : ℚ := approxNats n p / approxNats n (1/2)

lemma tail_bound {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (n : ℕ) :
    let err := -log (1-y) - ∑ i ∈ range n, y^(i+1) / ((i:ℝ)+1)
    0 ≤ err ∧ err ≤ (1-y)⁻¹ / ((n:ℝ)+1) := by
  have h := (hasSum_nat_add_iff' n).mpr
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hy] : |y| < 1))
  have geom := (hasSum_geometric_of_lt_one hy hy').div_const ((n:ℝ)+1)
  refine ⟨h.nonneg (fun _ => by positivity),sub_nonneg.mp ((geom.sub h).nonneg ?_)⟩
  intro k
  apply sub_nonneg.mpr
  refine (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hy hy'.le
    (show k ≤ k+n+1 by omega)) (by positivity : 0 ≤ ((k+n:ℕ):ℝ)+1)).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem term_error (n : ℕ) {p : ℚ} (h : (p:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ negMulLog (p:ℝ) - approxTerm n p ∧
      negMulLog (p:ℝ) - approxTerm n p ≤ 1 / ((n:ℝ)+1) := by
  rcases h.1.eq_or_lt with hp|hp
  · simp [approxTerm,negMulLog,← hp]
    positivity
  have hr := tail_bound (sub_nonneg.mpr h.2) (by linarith : 1 - (p:ℝ) < 1) n
  dsimp only at hr
  rw [sub_sub_cancel] at hr
  have lo := mul_nonneg hp.le hr.1
  have hi := mul_le_mul_of_nonneg_left hr.2 hp.le
  rw [← mul_div_assoc,mul_inv_cancel₀ hp.ne'] at hi
  unfold negMulLog approxTerm
  push_cast
  constructor <;> linarith only [lo,hi]

theorem nats_error (n : ℕ) {p : ℚ} (h : (p:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ binEntropy (p:ℝ) - approxNats n p ∧
      binEntropy (p:ℝ) - approxNats n p ≤ 2 / ((n:ℝ)+1) := by
  have hq : ((1-p : ℚ):ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    push_cast
    exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have hp := term_error n h
  have hq' := term_error n hq
  rw [Rat.cast_sub,Rat.cast_one] at hq'
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,approxNats,Rat.cast_add]
  rw [show (2:ℝ)/((n:ℝ)+1) = 2*(1/((n:ℝ)+1)) by ring]
  constructor <;> linarith only [hp.1,hp.2,hq'.1,hq'.2]

lemma approxNats_half {n : ℕ} (hn : 0 < n) : (1:ℝ)/2 ≤ (approxNats n (1/2):ℝ) := by
  have he : 1-(1/2:ℚ) = 1/2 := by norm_num
  rw [approxNats,he,approxTerm]
  have h : (1:ℚ)/2 ≤ ∑ i ∈ range n, (1-1/2:ℚ)^(i+1) / ((i:ℚ)+1) := by
    have hw := Finset.single_le_sum (f := fun i : ℕ => (1-1/2:ℚ)^(i+1) / ((i:ℚ)+1))
      (fun i _ => by rw [he]; positivity) (mem_range.mpr hn)
    norm_num at hw ⊢
    exact hw
  have h' : (1:ℚ)/2 ≤ 1/2 * (∑ i ∈ range n, (1-1/2:ℚ)^(i+1) / ((i:ℚ)+1)) +
      1/2 * (∑ i ∈ range n, (1-1/2:ℚ)^(i+1) / ((i:ℚ)+1)) := by linarith
  rw [show (1:ℝ)/2 = ((1/2:ℚ):ℝ) by norm_num]
  exact (Rat.cast_le (K := ℝ)).mpr h'

lemma quotient_error {b r l d δ : ℝ}
    (hl : 0 < l) (hb : b ∈ Set.Icc 0 l) (hd : 1/2 ≤ d)
    (hr : 0 ≤ b-r ∧ b-r ≤ δ) (he : 0 ≤ l-d ∧ l-d ≤ δ) :
    |r/d - b/l| ≤ 2*δ := by
  have hdp : 0 < d := by linarith
  have hx : 0 ≤ b/l := div_nonneg hb.1 hl.le
  have hy : b/l ≤ 1 := (div_le_one hl).mpr hb.2
  have lo := mul_nonneg he.1 hx
  have hi := (mul_le_of_le_one_right he.1 hy).trans he.2
  have eq := mul_div_cancel₀ b hl.ne'
  have hab : |r - d*(b/l)| ≤ δ :=
    abs_le.mpr ⟨by linarith only [lo,eq,hr.2],by linarith only [hi,eq,hr.1]⟩
  rw [div_sub' hdp.ne',abs_div,abs_of_pos hdp]
  apply (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num : (0:ℝ) < 1/2) hd).trans
  linarith only [hab]

theorem bits_error {n : ℕ} (hn : 0 < n) {p : ℚ} (h : (p:ℝ) ∈ Set.Icc (0:ℝ) 1) :
    |(approxBits n p : ℝ) - bitH p| ≤ 4/((n:ℝ)+1) := by
  have hh := nats_error n (p := 1/2) (by norm_num)
  rw [show ((1/2:ℚ):ℝ) = 2⁻¹ by norm_num,binEntropy_two_inv] at hh
  rw [approxBits,Rat.cast_div,bitH,show 4/((n:ℝ)+1) = 2*(2/((n:ℝ)+1)) by ring]
  exact quotient_error (log_pos (by norm_num))
    ⟨binEntropy_nonneg h.1 h.2,binEntropy_le_log_two⟩ (approxNats_half hn)
    (nats_error n h) hh

#print axioms term_error
#print axioms bits_error
end QGap.Letter
