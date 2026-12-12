import QGapFourthBridgeRisk

/-!
# Q9–Q10. From a single partial match to the fourth moment bounds

The same conditional input law, the same view and the same matching rule
are used for all mask rates. The physical score is normalized by N.
Only the weighted version of (9), supermodularity and the high score
from (15) are hypotheses about that score.
-/

open Finset Real QGapMasks QGapFourth
noncomputable section
namespace QGapNoise.Flagged
variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι] [Fintype α]
  (D : Flagged ι α Ω) (p : Draw ι α)

lemma delta_nn {δ : ℝ} (hd : D.δ univ ≤ δ) : 0 ≤ δ :=
  (D.W.E_nn (fun f => (D.branch f).deficit_nn univ univ ∅)).trans hd

lemma weighted_le {β : ℝ} (hb : 0 ≤ β) (w : α → ι → ℝ)
    (hw : ∀ f i, w f i ∈ Set.Icc 0 1) {z : α → ι → ℝ} (hz : ∀ f, Valid (z f)) :
    D.weighted univ (fun f i => 1 + β*w f i) z ≤ (1+β)*D.M univ z := by
  rw [weighted,M,← D.W.E_mul]
  refine D.W.E_mono fun f _ => ?_
  rw [← Masks.ev_scale]
  refine Masks.ev_le (hz f) fun J _ => ?_
  rw [pred,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [erase_empty]
  apply mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_of_le_one_right hb (hw f i).2))
  refine div_nonneg ?_ (by positivity)
  exact sum_nonneg fun w _ => mul_nonneg ((D.branch f).P.nn _) (sq_nonneg _)

namespace Draw
variable (p : Draw ι α)

def empty : Draw ι α := ⟨p.ρ,p.hr,p.small,fun _ _ => 0,fun _ _ => ⟨le_rfl,zero_le_one⟩⟩
def full : Draw ι α := ⟨p.ρ,p.hr,p.small,fun _ _ => 1,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩

def middle (h : ∀ f i, p.z f i ∈ Set.Icc (1/3:ℝ) (2/3)) : Draw ι α :=
  ⟨p.ρ,p.hr,p.small,fun f i => 3 * p.z f i - 1,fun f i =>
    ⟨by linarith only [(h f i).1],by linarith only [(h f i).2]⟩⟩

/- For actual two-valued rates the middle endpoint is precisely the
indicator of R_j = 1. The chord also works at intermediate rates. -/
omit [Fintype ι] in
lemma interpolate (hr : ∀ f i, p.z f i ∈ Set.Icc (1/3:ℝ) (2/3))
    (s : Finset ι) (W : Law α) (F : α → Finset ι → ℝ) (hF : ∀ f, Supermod (F f)) :
    3 * QGapMasks.signal s W.p F p.z ≤
      QGapMasks.signal s W.p F p.empty.z + QGapMasks.signal s W.p F (p.middle hr).z +
        QGapMasks.signal s W.p F p.full.z := by
  unfold QGapMasks.signal
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  let u := (p.middle hr).z f
  let v := blend u (p.full.z f) (1/2)
  have hu := (p.middle hr).valid f
  have hv : Valid v := by
    intro i
    simp only [v,u,blend,middle,full]
    constructor <;> linarith only [(hr f i).1,(hr f i).2]
  have he : blend (p.empty.z f) v (2/3) = p.z f := by
    funext i
    simp only [v,u,blend,empty,middle,full]
    ring
  have h₁ := ev_chord s (hF f) (p.empty.valid f) hv (Or.inl (fun i => (hv i).1))
    (show (2/3 : ℝ) ∈ unitI by norm_num [unitI])
  have h₂ := ev_chord s (hF f) hu (p.full.valid f) (Or.inl (fun i => (hu i).2))
    (show (1/2 : ℝ) ∈ unitI by norm_num [unitI])
  rw [he] at h₁
  change ev s v (F f) ≤ _ at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (W.nn f),mul_le_mul_of_nonneg_left h₂ (W.nn f)]

end Draw

variable [Nonempty ι]

lemma middle_rate (hr : ∀ f i, p.z f i ∈ Set.Icc (1/3:ℝ) (2/3)) :
    density (D.P (p.middle hr)) D.atom = 3*frac univ D.W.p p.z - 1 := by
  rw [D.density_eq]
  change D.W.E (fun f => (∑ i, (3*p.z f i - 1)) / (univ : Finset ι).card) =
    3 * D.W.E (fun f => (∑ i, p.z f i) / (univ : Finset ι).card) - 1
  have he (f : α → ℝ) : 3*D.W.E f - 1 = D.W.E (fun a => 3*f a - 1) := by
    rw [D.W.E_sub,D.W.E_mul,D.W.E_const]
  rw [he]
  refine D.W.E_congr fun f _ => ?_
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have hn := Data.card_pos_real ι
  rw [card_univ]
  field_simp

/-- All hypotheses of (22) except the correspondence and numerical
bounds follow from the explicit distribution. -/
theorem eq22 {δ δ₀ K : ℝ} {R : Rule ι (α × Finset Ω)}
    (h : D.Match p.ρ δ₀ K R)
    (hg : 0 < D.γ) (hsmall : D.γ^2 ≤ 1/4) (hd : D.δ univ ≤ δ)
    (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) :
    D.M univ p.z ≤ D.γ^2 * density (D.P p) D.atom -
      D.γ^4/6 * (density (D.P p) D.atom - share (D.P p) D.atom R) +
      R₄ D.γ δ δ₀ K (e₁ D.γ δ p.ρ) := by
  rw [← D.old_risk p]
  exact QGapFourth.eq22 hg hsmall (D.delta_nn hd) p.hr.le p.small hd₀ hK D.has_noise
    (D.valid p h) (D.penalty p h) (D.old_mean p) (D.rich_mean p)
    (D.budget10 p hd) (D.budget23 p hd)

lemma endpoint {δ δ₀ K β : ℝ} {R : Rule ι (α × Finset Ω)}
    (h : D.Match p.ρ δ₀ K R)
    (hg : 0 < D.γ) (hsmall : D.γ^2 ≤ 1/4) (hd : D.δ univ ≤ δ)
    (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hb : β ∈ Set.Icc 0 1)
    {L : ℝ} (h9 : L ≤ (1+β) * D.M univ p.z) :
    L ≤ D.γ^2 * density (D.P p) D.atom + β * D.γ^2 + 2 * R₄ D.γ δ δ₀ K (e₁ D.γ δ p.ρ) := by
  let e : Estimates (D.P p) D.noise D.atom signs D.γ δ p.ρ β :=
    ⟨L,D.m,D.n,D.old_mean p,D.rich_mean p,by rw [D.old_risk]; exact h9,
      D.budget10 p hd,D.budget23 p hd⟩
  exact e.endpoint hg hsmall (D.delta_nn hd) p.hr.le p.small hd₀ hK D.has_noise
    (D.valid p h) (D.penalty p h) hb.1 hb.2


omit [Fintype α] [Fintype Ω] in
lemma final_le (a : Data ι (α × Finset Ω)) (R : Rule ι (α × Finset Ω)) :
    a.finalPenalty R ≤ a.penalty R + (1 - a.coverage R) := by
  let b := {a with J := univ}
  have he : a.occupied R ⊆ b.occupied R := by
    unfold Data.occupied Data.cols
    exact image_mono _ (inter_subset_inter (subset_univ _) (Subset.refl _))
  apply (Data.final_penalty_le b R rfl).trans
  refine add_le_add le_rfl (sub_le_sub_left ?_ _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card he) (by positivity)

lemma final_transfer {δ₀ K : ℝ} {R : Rule ι (α × Finset Ω)}
    (h : D.Match p.ρ δ₀ K R) :
    (D.P p).E (fun u => (D.atom u).finalPenalty R) ≤
      δ₀ + (1 - share (D.P p.full) D.atom R) := by
  have he : (D.P p).E (fun u => (D.atom u).finalPenalty R) =
      (D.P p.full).E (fun u => (D.atom u).finalPenalty R) := by
    rw [D.noJ p _ (fun _ _ _ _ _ => rfl),D.noJ p.full _ (fun _ _ _ _ _ => rfl)]
    rfl
  rw [he]
  have h' := (D.P p.full).mono fun u => final_le (D.atom u) R
  rw [QGapFourth.Law.add,QGapFourth.Law.sub,QGapFourth.Law.const] at h'
  exact h'.trans (add_le_add (D.penalty p.full h) le_rfl)

/-- Equation (26) obtained from (22) at the three chord endpoints. A new
mask law changes neither the view nor the matching rule. -/
theorem complete_cost {δ δ₀ K β : ℝ} {R : Rule ι (α × Finset Ω)}
    (h : D.Match p.ρ δ₀ K R)
    (hg : 0 < D.γ) (hsmall : D.γ^2 ≤ 1/4) (hd : D.δ univ ≤ δ)
    (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hb : β ∈ Set.Icc 0 1)
    (hr : ∀ f i, p.z f i ∈ Set.Icc (1/3 : ℝ) (2/3))
    (F : α → Finset ι → ℝ) (hF : ∀ f, Supermod (F f))
    (h9 : ∀ z, (∀ f, Valid (z f)) → QGapMasks.signal univ D.W.p F z ≤
      (1+β)*D.M univ z)
    (h15 : D.γ^2 * frac univ D.W.p p.z - β * D.γ^2 ≤ QGapMasks.signal univ D.W.p F p.z) :
    (D.P p).E (fun u => (D.atom u).finalPenalty R) ≤ η D.γ δ δ₀ K p.ρ β := by
  have hz : density (D.P p.empty) D.atom = 0 := by
    rw [D.density_eq]
    exact frac_uniform univ_nonempty D.W.total 0
  have ho : density (D.P p.full) D.atom = 1 := by
    rw [D.density_eq]
    exact frac_uniform univ_nonempty D.W.total 1
  let q := p.middle hr
  have h15' : D.γ^2 * (1 + density (D.P q) D.atom) / 3 - β * D.γ^2 ≤
      QGapMasks.signal univ D.W.p F p.z := by
    rw [D.middle_rate p hr]
    linarith only [h15]
  have h0 := D.endpoint p.empty h hg hsmall hd hd₀ hK hb (h9 _ p.empty.valid)
  rw [hz,mul_zero,zero_add] at h0
  have h1 := D.endpoint q h hg hsmall hd hd₀ hK hb (h9 _ q.valid)
  have hpos : 0 ≤ R₄ D.γ δ δ₀ K (e₁ D.γ δ p.ρ) := by
    have hd' := D.delta_nn hd
    unfold R₄ e₃ e₂
    positivity
  have hlo := full_lower hb.1 hpos h15' (p.interpolate hr univ D.W F hF)
    h0 h1 (h9 _ p.full.valid)
  have hhi := D.eq22 p.full h hg hsmall hd hd₀ hK
  rw [ho,mul_one,show p.full.ρ = p.ρ from rfl] at hhi
  apply (D.final_transfer p h).trans
  refine add_le_add le_rfl ?_
  apply (le_div_iff₀ (by positivity : 0 < D.γ^4)).mpr
  linarith only [hlo,hhi]


/-- Both bounds from (9), the high score, and the single assignment (21).
The tag pair uses the actual flag and the permutation chosen from the
original view. No readout, noise or predictor axioms are supplied. -/
theorem eq26eq28 {δ δ₀ K β : ℝ} {R : Rule ι (α × Finset Ω)}
    (h : D.Match p.ρ δ₀ K R)
    (hg : 0 < D.γ) (hsmall : D.γ^2 ≤ 1/4) (hd : D.δ univ ≤ δ)
    (hd₀ : 0 ≤ δ₀) (hK : 0 ≤ K) (hb : β ∈ Set.Icc 0 1)
    (w : α → ι → ℝ) (hw : ∀ f i, w f i ∈ Set.Icc 0 1)
    (hr : ∀ f i, p.z f i ∈ Set.Icc (1/3 : ℝ) (2/3))
    (F : α → Finset ι → ℝ) (hF : ∀ f, Supermod (F f))
    (h9 : ∀ z, (∀ f, Valid (z f)) → QGapMasks.signal univ D.W.p F z ≤
      D.weighted univ (fun f i => 1 + β * w f i) z)
    (h15 : D.γ^2 * frac univ D.W.p p.z - β * D.γ^2 ≤ QGapMasks.signal univ D.W.p F p.z) :
    (D.P p).E (fun u => (D.atom u).finalPenalty R) ≤ η D.γ δ δ₀ K p.ρ β ∧
    QGapMasks.signal univ D.W.p F p.z ≤ D.γ^2 * density (D.P p) D.atom +
      β*D.γ^2 * tagged (D.P p) D.atom R (fun d => w d.1) (fun d => p.z d.1) +
      (R₄ D.γ δ δ₀ K (e₁ D.γ δ p.ρ) +
        β*D.γ^2 * e₄ (e₁ D.γ δ p.ρ) (η D.γ δ δ₀ K p.ρ β)) := by
  have h9' := fun z hz => (h9 z hz).trans (D.weighted_le hb.1 w hw hz)
  have h26 := D.complete_cost p h hg hsmall hd hd₀ hK hb hr F hF h9' h15
  refine ⟨h26,?_⟩
  apply QGapFourth.eq28 hg hsmall (D.delta_nn hd) p.hr.le p.small hb.1 hd₀ hK
    D.has_noise (D.valid p h) (D.penalty p h) (D.old_mean p) (D.rich_mean p)
    (D.budget10 p hd) (D.budget23 p hd) h26 (fun d => w d.1) (fun d => p.z d.1)
    (fun d i => hw d.1 i) (D.rates p)
  exact (h9 p.z p.valid).trans_eq (D.weighted_risk p (fun f i => 1 + β * w f i)).symm

#print axioms eq22
#print axioms Draw.interpolate
#print axioms complete_cost
#print axioms eq26eq28

end QGapNoise.Flagged
