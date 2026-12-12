import QGapSpectrumBridge
import QGapFourthBridge

/-!
# Q8–Q10 on one finite experiment

The high-score assumptions give one rule valid for all later column draws.
The final mistakes and the weighted permutation reward are evaluated after
integrating out the column draw. They use precisely the same record law as
the lower bound on the remaining entropy of X.
-/
open Finset Real QGapMasks QGapFourth
noncomputable section
namespace QGapNoise.Flagged
variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι] [Fintype α]
  (D : Flagged ι α Ω) (p : Draw ι α)

/-- Expectation over the initial sample, mixture masks and BSC only. -/
def observed (ρ : ℝ) (g : α → Finset ι → Finset ι → Model.Space ι Ω → ℝ) : ℝ :=
  D.W.E (fun f => joint univ ρ (fun S T => (D.branch f).P.E (g f S T)))

/-- Conditional entropy of the whole input string given the observation.
Only X is added in the finer partition. -/
def remaining (ρ : ℝ) : ℝ :=
  D.W.E (fun f => joint univ ρ (fun S T => (D.branch f).P.H ((D.branch f).Z univ T) -
    (D.branch f).P.H ((D.branch f).Z S T)))

lemma penalty_observed (R : Rule ι (α × Finset Ω)) :
    (D.P p).E (fun u => (D.atom u).finalPenalty R) =
      D.observed p.ρ (fun f S T w => (D.data f S T ∅ w).finalPenalty R) :=
  D.noJ p _ (fun _ _ _ _ _ => rfl)

variable [Nonempty ι]

/-- The reward is unnormalized, as in (28). -/
def reward (R : Rule ι (α × Finset Ω)) (w : α → ι → ℝ) : ℝ :=
  D.observed p.ρ (fun f S T u =>
    ∑ i, w f i * p.z f ((R (D.data f S T ∅ u).view).complete i))

lemma reward_eq (R : Rule ι (α × Finset Ω)) (w : α → ι → ℝ) :
    (Fintype.card ι : ℝ) * tagged (D.P p) D.atom R (fun d => w d.1) (fun d => p.z d.1) =
      D.reward p R w := by
  rw [tagged,← QGapFourth.Law.scale,D.noJ p _ (fun _ _ _ _ _ => rfl)]
  have hn := (Data.card_pos_real ι).ne'
  simp only [QGapFourth.Law.uniformE,mul_div_cancel₀ _ hn]
  rfl

lemma density_total : (Fintype.card ι : ℝ) * density (D.P p) D.atom =
    D.W.E (fun f => ∑ i, p.z f i) := by
  rw [D.density_eq]
  change _ * D.W.E (fun f => (∑ i, p.z f i) / (univ : Finset ι).card) = _
  rw [← D.W.E_mul,card_univ]
  simp only [mul_div_cancel₀ _ (Data.card_pos_real ι).ne']

private lemma unpaid (S T : Finset ι) :
    let N : ℝ := Fintype.card ι
    N * D.unread univ S T =
      N - S.card - D.W.E (fun f => (D.branch f).P.H ((D.branch f).Z univ T) -
        (D.branch f).P.H ((D.branch f).Z S T)) := by
  dsimp only
  rw [unread,← D.W.E_mul,card_univ]
  simp only [mul_div_cancel₀ _ (Data.card_pos_real ι).ne']
  rw [D.W.E_sub,D.W.E_const]

omit [Fintype ι] [Nonempty ι] in
private lemma mixed_sub (s : Finset ι) (ρ : ℝ) (f g : Finset ι → ℝ) :
    mixed s ρ (fun a => f a - g a) = mixed s ρ f - mixed s ρ g := by
  simp only [mixed,mul_sub,sum_sub_distrib]

lemma remaining_lower {δ : ℝ} (hd : D.δ univ ≤ δ) :
    (1 - (δ + 2*p.ρ + 2*p.ρ*D.C)) * Fintype.card ι ≤ D.remaining p.ρ := by
  have he := mul_le_mul_of_nonneg_left
    ((D.unread_entropy (s := univ) univ_nonempty p.hr p.small.le).trans
      (add_le_add_left hd _)) (Data.card_pos_real ι).le
  have hs := Masks.mixed_affine (s := (univ : Finset ι)) p.hr (zero_le_one' ℝ) 0
  simp only [zero_add,one_mul,card_univ] at hs
  have heq : D.remaining p.ρ = joint univ p.ρ (fun S T => D.W.E
      (fun f => (D.branch f).P.H ((D.branch f).Z univ T) -
        (D.branch f).P.H ((D.branch f).Z S T))) := by
    simp only [remaining,joint,mixed,Law.E_sum,Law.E_mul]
  rw [heq,joint]
  rw [joint,← Masks.mixed_scale] at he
  simp_rw [← Masks.mixed_scale univ p.ρ (Fintype.card ι : ℝ),D.unpaid] at he
  simp only [mixed_sub,Masks.mixed_const p.hr] at he
  linarith only [he,hs]

lemma roundFee_nonneg {ρ γ z₀ : ℝ} (hρ : 0 < ρ) (hg : 0 < γ) (hz : 0 ≤ z₀) :
    0 ≤ roundFee ρ γ z₀ := by
  unfold roundFee spectralFee QGapSpectrum.D₀
  dsimp only
  positivity

/-- Equations (21), (22), (26) and (28) together, along with the remaining
entropy needed to resample the flags. The conclusion of (22) is simultaneous
in the choice of column rates, including the two deterministic endpoints.
No matching, signal prediction, or matrix estimate is an input. -/
theorem rigidity {δ β : ℝ}
    (hrho : 3*p.ρ ≤ 1/2) (hg : 0 < D.γ) (hsmall : D.γ^2 ≤ 1/12)
    (hd : D.δ univ ≤ δ) (hδ : δ ≤ 6*(D.γ^2)^3) (hb : β ∈ Set.Icc 0 (D.γ^2))
    (w : α → ι → ℝ) (hw : ∀ f i, w f i ∈ Set.Icc 0 1)
    (hr : ∀ f i, p.z f i ∈ Set.Icc (1/3 : ℝ) (2/3))
    (F : α → Finset ι → ℝ) (hF : ∀ f, Supermod (F f))
    (h9 : ∀ z, (∀ f, Valid (z f)) → QGapMasks.signal univ D.W.p F z ≤
      D.weighted univ (fun f i => 1 + β * w f i) z)
    (h15 : D.γ^2 * frac univ D.W.p p.z - β * D.γ^2 ≤ QGapMasks.signal univ D.W.p F p.z) :
    let N : ℝ := Fintype.card ι
    let K := (1+p.ρ)/√D.γ
    let δ₀ := roundFee p.ρ D.γ (δ + 2*p.ρ*D.C)
    let err := η D.γ δ δ₀ K p.ρ β
    let rem := R₄ D.γ δ δ₀ K (e₁ D.γ δ p.ρ)
    ∃ R, D.Match p.ρ δ₀ K R ∧
      (∀ q : Draw ι α, q.ρ = p.ρ →
        D.M univ q.z ≤ D.γ^2 * density (D.P q) D.atom -
          D.γ^4/6 * (density (D.P q) D.atom - share (D.P q) D.atom R) + rem) ∧
      (1-(δ+2*p.ρ+2*p.ρ*D.C))*N ≤ D.remaining p.ρ ∧
      D.observed p.ρ (fun f S T u => (D.data f S T ∅ u).finalPenalty R) ≤ err ∧
      N*QGapMasks.signal univ D.W.p F p.z ≤
        D.γ^2 * D.W.E (fun f => ∑ i, p.z f i) + β*D.γ^2 * D.reward p R w +
        N * (rem + β*D.γ^2 * e₄ (e₁ D.γ δ p.ρ) err) := by
  have hρ := p.hr
  have hq : D.γ^2 ≤ 1/4 := by linarith
  have hb' : β ∈ Set.Icc 0 1 := ⟨hb.1, hb.2.trans (by linarith)⟩
  have hK : 0 ≤ (1+p.ρ)/√D.γ := by positivity
  have hδ₀ : 0 ≤ roundFee p.ρ D.γ (δ + 2*p.ρ*D.C) := by
    obtain ⟨f⟩ := D.W.exists_point
    have hc : 0 ≤ D.C := (D.common f) ▸ (D.branch f).C_nn
    have hδ' := D.delta_nn hd
    exact roundFee_nonneg hρ hg (by positivity)
  have h15' := (sub_le_sub_left (show β * D.γ^2 ≤ (D.γ^2)^2 by
    rw [sq (D.γ^2)]
    exact mul_le_mul_of_nonneg_right hb.2 (sq_nonneg _)) _).trans h15
  obtain ⟨R,hR⟩ := D.match_of_transfer hρ hrho hg hsmall hd hδ hb F hF p.z hr
    (fun z hz => (h9 z hz).trans (D.weighted_le hb.1 w hw hz)) h15'
  obtain ⟨h26,h28⟩ := D.eq26eq28 p hR hg hq hd hδ₀ hK hb' w hw hr F hF h9 h15
  rw [D.penalty_observed] at h26
  refine ⟨R,hR,?_,D.remaining_lower p hd,h26,?_⟩
  · intro q h
    have hR' : D.Match q.ρ (roundFee p.ρ D.γ (δ+2*p.ρ*D.C)) ((1+p.ρ)/√D.γ) R := by
      rw [h]
      exact hR
    have h22 := D.eq22 q hR' hg hq hd hδ₀ hK
    rw [h] at h22
    exact h22
  · rw [← D.reward_eq,← D.density_total]
    have h := mul_le_mul_of_nonneg_left h28 (Data.card_pos_real ι).le
    linarith only [h]

#print axioms remaining_lower
#print axioms rigidity
end QGapNoise.Flagged
