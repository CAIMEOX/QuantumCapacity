import QuantumCapacity.Blocks.Continuity

/-! One effective finite test at each positive block length. Success
certifies a strict lower bound. Failure bounds the *entire* optimization
by the threshold plus one bit per use, independently of the witness. -/
noncomputable section
namespace QuantumCapacity.Blocks
open QGapCompiler QCut
open scoped Classical
set_option maxHeartbeats 700000

def overhead (x : ChoiCode) (r : Fraction) (n : ℕ) :=
  (x.1+1)^n * (x.2.1+1)^n + n*(r.1+r.2.1)*2

def terms (x : ChoiCode) (r : Fraction) (n : ℕ) := 16 * overhead x r n + 1

def Pass (x : ChoiCode) (r : Fraction) (n : ℕ) : Prop :=
  ∃ w : Net x n, 0 < mass (val ∘ w) ∧
    margin x r n (terms x r n) < score x n (terms x r n) (val ∘ w)

private theorem log_upper (r : Fraction) (n m : ℕ) :
    (n:ℝ) * r.value * ln2 m ≤ (n:ℝ) * r.value * Real.log 2 +
      (n:ℝ) * (r.1+r.2.1 : ℕ) * 2 / ((m:ℝ)+1) := by
  have hb : |r.value| ≤ ((r.1+r.2.1:ℕ):ℝ) := by
    rw [Fraction.value,abs_div,abs_of_pos (by positivity : 0 < (r.2.2:ℝ)+1),Nat.cast_add]
    apply le_trans (div_le_self (by positivity) (le_add_of_nonneg_left (by positivity)))
    exact (abs_sub _ _).trans_eq (by simp)
  obtain ⟨hpos,herr⟩ := ln2_error m
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)) herr
    hpos (by positivity)
  rw [← mul_div_assoc] at h
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (neg_le_abs r.value) (Nat.cast_nonneg n)) hpos
  linarith only [ht,h]

private theorem truncation (x : ChoiCode) (r : Fraction) (n : ℕ) :
    2 * ((((x.1+1)^n * (x.2.1+1)^n : ℕ):ℝ) +
      (n:ℝ) * (r.1+r.2.1 : ℕ) * 2) / ((terms x r n:ℝ)+1) < 1/4 := by
  have he : (overhead x r n:ℝ) = (((x.1+1)^n * (x.2.1+1)^n : ℕ):ℝ) +
      (n:ℝ) * (r.1+r.2.1 : ℕ) * 2 := by unfold overhead; push_cast; rfl
  rw [← he,div_lt_iff₀ (by positivity : 0 < (terms x r n:ℝ)+1),terms]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (overhead x r n)]

theorem detected {x : ChoiCode} (hj : Channel x.matrix) (r : Fraction)
    {n : ℕ} {v : Ix x n → ℂ} (hv : 0 < mass v)
    (h : (n:ℝ) * r.value + 1/2 < referenceInfo x.matrix (pureM v)) :
    margin x r n (terms x r n) < score x n (terms x r n) v := by
  let m := terms x r n
  let W := act (stack (fun _ : Fin n => x.matrix)) (pureM v)
  have hw : Density W := (stack_channel (N := Fin n) (fun _ => hj)).output (pureM_valid _ hv).1
  have ht := (entropy_error hw m).1
  have hb := (entropy_error hw.discarded m).2
  have hd : (Fintype.card (Unit × (Fin n → x.Out)):ℝ) / ((m:ℝ)+1) ≤
      (((x.1+1)^n * (x.2.1+1)^n : ℕ):ℝ) / ((m:ℝ)+1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [Fintype.card_prod, Fintype.card_unit, one_mul, Fintype.card_fun,
      ChoiCode.Out,Fintype.card_fin]
    exact_mod_cast Nat.le_mul_of_pos_left _ (by positivity : 0 < (x.1+1)^n)
  have hs := hb.trans hd
  change (n:ℝ) * r.value + 1/2 < (vn (discard W) - vn W) / Real.log 2 at h
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))] at h
  have hu := truncation x r n
  rw [mul_add,add_div,mul_div_assoc 2,mul_div_assoc 2] at hu
  change margin x r n m < entropy m (discard W) - entropy m W
  rw [margin,add_div]
  have hl := log_upper r n m
  dsimp only [m] at ht hs hl ⊢
  linarith only [ht,hs,hl,h,hu,log2_half]

theorem pass_of_large {x : ChoiCode} (hj : Channel x.matrix) (r : Fraction)
    {n : ℕ} (hn : 0 < n) (h : r.value + 1 < a x.matrix n / n) : Pass x r n := by
  rw [lt_div_iff₀' (by positivity : 0 < (n:ℝ)), a, lt_ciSup_iff (test_bounded hj n)] at h
  obtain ⟨M,hM⟩ := h
  obtain ⟨w,hw,he⟩ := reference_cover x n hj M
  refine ⟨w,hw,detected hj r hw ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hn',hM,(abs_lt.mp he).1]

theorem pass_sound {x : ChoiCode} (hj : Channel x.matrix) {r : Fraction}
    {n : ℕ} (hn : 0 < n) (h : Pass x r n) : r.value < a x.matrix n / n := by
  obtain ⟨w,hw,he⟩ := h
  rw [lt_div_iff₀' (by positivity : 0 < (n:ℝ)), a, lt_ciSup_iff (test_bounded hj n)]
  refine ⟨⟨pureM (val ∘ w),pureM_valid _ hw⟩,?_⟩
  exact (reference_iff hj r n _ hw).mpr ⟨_,Nat.succ_pos _,he⟩

end QuantumCapacity.Blocks
end
