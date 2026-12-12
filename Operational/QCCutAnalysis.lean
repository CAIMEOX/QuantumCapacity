import QCCutAnalysisEntropy
import QCCutAnalysisVectors
import QGapOperational

/-!
# Strict lower cuts for arbitrary valid Choi descriptions

We compare the two entropies in nats, with log 2 approximated by its own
finite series. The full joint output dimension bounds the error for each
entropy. The errors have the same sign, so their difference still uses
only this dimension once.
-/
noncomputable section
open Matrix Finset QGapCompiler
namespace QuantumCapacity.QCut

private lemma log_cost (r : Fraction) (n m : ℕ) :
    |(n:ℝ) * r.value * (Real.log 2 - ln2 m)| ≤
      (n:ℝ) * (r.1 + r.2.1 : ℕ) * 2 / ((m:ℝ)+1) := by
  have hr : |r.value| ≤ ((r.1 + r.2.1 : ℕ):ℝ) := by
    unfold Fraction.value
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < r.2.2+1), Nat.cast_add]
    refine (div_le_self (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans ?_
    exact abs_le.mpr ⟨by linarith [(Nat.cast_nonneg r.1 : (0:ℝ) ≤ r.1)],
      by linarith [(Nat.cast_nonneg r.2.1 : (0:ℝ) ≤ r.2.1)]⟩
  obtain ⟨hlo,hhi⟩ := ln2_error m
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_of_nonneg hlo, mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)) hhi hlo (by positivity)

private lemma joint_error {R B : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype B] [DecidableEq B] {W : Square (R × B)} (h : Density W) (m : ℕ) :
    |(entropy m (discard W) - entropy m W) - (vn (discard W) - vn W)| ≤
      (Fintype.card (R × B):ℝ) / ((m:ℝ)+1) := by
  obtain ⟨hlo,hhi⟩ := entropy_error h m
  obtain ⟨hlo',hhi'⟩ := entropy_error h.discarded m
  have hd : (Fintype.card (Unit × B):ℝ) ≤ Fintype.card (R × B) := by
    rw [Fintype.card_prod, Fintype.card_unit, one_mul, Fintype.card_prod]
    exact_mod_cast Nat.le_mul_of_pos_left _ Fintype.card_pos
  have he := hhi'.trans (div_le_div_of_nonneg_right hd (by positivity))
  exact abs_le.mpr ⟨by linarith only [hlo,he], by linarith only [hhi,hlo']⟩

private lemma strict_iff {d K : ℝ} {f : ℕ → ℝ}
    (h : ∀ m : ℕ, d - 2*K/((m:ℝ)+1) ≤ f m ∧ f m ≤ d) :
    0 < d ↔ ∃ m : ℕ, 0 < m ∧ 0 < f m := by
  constructor
  · intro hd
    obtain ⟨m,hm⟩ := exists_nat_gt (2*K/d)
    have he : 2*K/(((m+1:ℕ):ℝ)+1) < d := by
      rw [div_lt_iff₀' (by positivity : (0:ℝ) < ((m+1:ℕ):ℝ)+1)]
      rw [div_lt_iff₀ hd] at hm
      push_cast
      linarith only [hd,hm]
    exact ⟨m+1, Nat.succ_pos m, (sub_pos.mpr he).trans_le (h _).1⟩
  · rintro ⟨m,_,hm⟩
    exact hm.trans_le (h _).2

/-- At a fixed nonzero vector the finite inequalities certify precisely the
strict bound for reference information, without testing equality of entropies. -/
theorem reference_iff {x : ChoiCode} (hj : Channel x.matrix) (r : Fraction)
    (n : ℕ) (u : Ix x n → ℂ) (hu : 0 < mass u) :
    (n:ℝ) * r.value < referenceInfo x.matrix (pureM u) ↔
      ∃ m : ℕ, 0 < m ∧ margin x r n m < score x n m u := by
  let W := act (stack (fun _ : Fin n => x.matrix)) (pureM u)
  have hw : Density W :=
    (stack_channel (N := Fin n) (fun _ => hj)).output (pureM_valid u hu).1
  let D : ℝ := (((x.1+1)^n * (x.2.1+1)^n : ℕ):ℝ)
  let P : ℝ := (n:ℝ) * (r.1 + r.2.1 : ℕ) * 2
  let d := (vn (discard W) - vn W) - (n:ℝ) * r.value * Real.log 2
  let f := fun m => score x n m u - margin x r n m
  have he (m : ℕ) : d - 2*(D+P)/((m:ℝ)+1) ≤ f m ∧ f m ≤ d := by
    have ha : |(entropy m (discard W) - entropy m W) - (vn (discard W) - vn W)| ≤
        D / ((m:ℝ)+1) := by
      simpa only [D,Fintype.card_prod,Fintype.card_fun,ChoiCode.In,ChoiCode.Out,Fintype.card_fin]
        using joint_error hw m
    have hb : |(n:ℝ) * r.value * (Real.log 2 - ln2 m)| ≤ P / ((m:ℝ)+1) := log_cost r n m
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
    have ht : f m = (entropy m (discard W) - entropy m W) -
        ((n:ℝ) * r.value * ln2 m + (D+P)/((m:ℝ)+1)) := rfl
    rw [ht,mul_div_assoc,add_div]
    unfold d
    constructor <;> linarith only [ha₁,ha₂,hb₁,hb₂]
  change (n:ℝ) * r.value < (vn (discard W) - vn W) / Real.log 2 ↔ _
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), ← sub_pos]
  simpa only [d,f,sub_pos] using strict_iff he

private lemma exists_block {x : ChoiCode} (hj : Channel x.matrix) (r : Fraction) :
    r.value < regularized x.matrix ↔
      ∃ n : ℕ, 0 < n ∧ ∃ M : Inputs n x.In,
        (n:ℝ) * r.value < referenceInfo x.matrix M.val := by
  rw [regularized, lt_ciSup_iff (reg_bounded hj)]
  constructor
  · rintro ⟨n,hn⟩
    rw [lt_div_iff₀' (by positivity : (0:ℝ) < n+1), a,
      lt_ciSup_iff (test_bounded hj (n+1))] at hn
    refine ⟨n+1, Nat.succ_pos n, ?_⟩
    simpa only [Nat.cast_succ] using hn
  · rintro ⟨n,hn,M,hm⟩
    cases n with
    | zero => exact False.elim (lt_irrefl _ hn)
    | succ n =>
      refine ⟨n, ?_⟩
      rw [lt_div_iff₀' (by positivity : (0:ℝ) < n+1), a,
        lt_ciSup_iff (test_bounded hj (n+1))]
      exact ⟨M, by simpa only [Nat.cast_succ] using hm⟩

/-- Only validity of the given description is assumed. Neither the dimension,
the chosen block length nor the series order is globally bounded. -/
theorem capacity_iff {x : ChoiCode} {N : x.System} (hx : x.Presents N) (r : Fraction)
    (idx : (n : ℕ) → Ix x n → ℕ) (hi : ∀ n, Function.Injective (idx n)) :
    N.quantumCapacity > r.value ↔ ∃ c : Witness, Accepts x r c (idx c.1) := by
  have hj : Channel x.matrix := hx.2 ▸ channel_of_qit N
  rw [Operational.capacity_eq, hx.2, gt_iff_lt, exists_block hj r]
  constructor
  · rintro ⟨n,hn,M,hM⟩
    obtain ⟨u,hu,he⟩ := exists_vector M
    rw [← he] at hM
    obtain ⟨m,hm,hs⟩ := (reference_iff hj r n u hu).mp hM
    obtain ⟨v,hv,hw⟩ := strict_rational (idx n) (hi n) (continuousAt_score x n m u hu) hu hs
    exact ⟨(n,m,v),hn,hm,hv,hw⟩
  · rintro ⟨⟨n,m,v⟩,hn,hm,hu,hs⟩
    let u := amplitudes v (idx n)
    refine ⟨n,hn,⟨pureM u, pureM_valid u hu⟩, ?_⟩
    exact (reference_iff hj r n u hu).mpr ⟨m,hm,hs⟩

#print axioms reference_iff
#print axioms capacity_iff
end QuantumCapacity.QCut
end
