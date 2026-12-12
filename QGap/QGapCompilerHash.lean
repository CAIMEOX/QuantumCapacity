import QGapCompilerCQ
import QGapPerfectCertified

/-! The hash output and its ideal comparison have equal quantum
marginals by state_mean, not merely close marginals. This suffices
for the full one-call entropy certificate with no continuity axiom. -/
noncomputable section
open Matrix Finset QGap.Activity QGap.Perfect QGapHash
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QGapCompiler

section Hash
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma hash_total (u γ : ℝ) (M : Code I J) :
    ∑ z, cqM (flat (Bits I)) (applyCode M) (wire u γ) z =
      ∑ z, cqM (flat (Bits J)) id (fun _ => thermal I u) z := by
  have hs : average (flat (Bits I)) (wire u γ) =
      average (flat (Bits J)) (fun _ => thermal I u : Bits J → State I) := by
    ext i j
    change (flat (Bits I)).E (fun x => state u γ x i j) =
      (flat (Bits J)).E (fun _ => thermal I u i j)
    rw [QGapNoise.Law.E_const, flat_E]
    exact state_mean u γ i j
  exact (cqM_total _ _ _).trans ((congrArg complexify hs).trans
    (cqM_total (flat (Bits J)) id (fun _ => thermal I u : Bits J → State I)).symm)

theorem hash_loss {u γ v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hg : |γ| ≤ 1)
    (M : Code I J) (hv : 0 < v) (hc : cost u γ M ≤ 2*v) :
    (Fintype.card J : ℝ) - oneCall perfectEntropy u γ M ≤
      v * Fintype.card J + (1+v)*QGapSignals.bitH (v/(1+v)) := by
  let A := cqM (flat (Bits I)) (applyCode M) (wire u γ)
  let B := cqM (flat (Bits J)) id (fun _ => thermal I u)
  have hx : ∀ x : Bits I, Physical (wire u γ x) := state_physical hu hg
  have hy : ∀ _ : Bits J, Physical (thermal I u) := fun _ => thermal_physical hu
  have ha : Family A := cqM_family _ _ _ hx
  have hb : Family B := cqM_family _ _ _ hy
  have he (z : Bits J) : asComplex (delta u γ M z) = A z - B z := by
    ext i j
    change (delta u γ M z i j : ℂ) = A z i j - B z i j
    rw [actual_block u γ M z i j, Complex.ofReal_sub]
    rfl
  have hh := same_marginal ha hb (hash_total u γ M) _ (delta_hermitian u γ M) he hv hc
  have hz : Real.log (Fintype.card (Bits J)) / Real.log 2 = Fintype.card J := by
    rw [cards,Real.log_pow,mul_div_cancel_right₀ _ (by positivity)]
  have h := bits_mono hh
  have hid := cq_ideal (I := I) (Z := Bits J) perfectEntropy (thermal I u)
  rw [hz] at hid
  conv_lhs => rw [← hid]
  rw [oneCall,cq_vn _ _ _ hy,cq_vn _ _ _ hx, hash_total u γ M]
  change bits ((∑ z, vn (B z)) - vn (∑ z, B z)) -
    bits ((∑ z, vn (A z)) - vn (∑ z, B z)) ≤ _
  unfold bits
  rw [← sub_div, sub_sub_sub_cancel_right]
  refine h.trans_eq ?_
  unfold bits QGapSignals.bitH
  rw [add_div, mul_div_assoc, hz, mul_div_assoc]

theorem certified : QGap.Perfect.Certified perfectEntropy := by
  intro I J _ _ _ _ u γ v hu hg M hc hv _
  have h := hash_loss hu hg M hv (hc.le.trans (by linarith))
  linarith only [h,mul_nonneg hv.le (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]

#print axioms hash_loss
#print axioms certified
end Hash
end QGapCompiler
