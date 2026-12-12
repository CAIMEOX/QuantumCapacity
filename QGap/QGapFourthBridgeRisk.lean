import QGapFourthBridgeMean

/-!
# Identifying the fourth moment budgets with the finite mask model

The risk and the binary loss of each predictor are integrated under the
same law as their test identities. The mask rates are conditional on the
exact view used by the matching rule.
-/
open Finset Real QGapMasks QGapFourth
noncomputable section
namespace QGapNoise.Flagged
variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι] [Fintype α]
  (D : Flagged ι α Ω) (p : Draw ι α)

omit [Fintype ι] in
lemma joint_congr {s : Finset ι} {ρ : ℝ} {F G : Finset ι → Finset ι → ℝ}
    (h : ∀ S T, F S T = G S T) : joint s ρ F = joint s ρ G :=
  congrArg (joint s ρ) (funext fun S => funext (h S))

lemma density_eq : density (D.P p) D.atom = frac univ D.W.p p.z := by
  rw [density,P_E]
  change _ = D.W.E (fun f => (∑ i ∈ univ, p.z f i) / (univ : Finset ι).card)
  refine D.W.E_congr fun f _ => ?_
  change ev univ (p.z f) (fun J => joint univ p.ρ (fun _ _ =>
    (D.branch f).P.E (fun _ => J.card / (Fintype.card ι:ℝ)))) = _
  simp only [Law.E_const,mixed_fixed p.hr,ev,← mul_div_assoc,← sum_div,card_univ]
  rw [← Masks.ev_card univ (p.z f)]
  rfl

omit [Fintype ι] in
lemma active_ev (s : Finset ι) (z : ι → ℝ) {j : ι} (hj : j ∈ s) :
    ev s z (fun J => if j ∈ J then 1 else 0) = z j := by
  have h : ev (s.erase j) z (fun J => if j ∈ J then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro J hJ
    simp [notMem_mono (mem_powerset.mp hJ) (notMem_erase j s)]
  have he := ev_insert (notMem_erase j s) z (fun J => if j ∈ J then 1 else 0)
  rw [insert_erase hj,h] at he
  simpa only [mem_insert_self,ite_true,ev_const,mul_zero,zero_add,mul_one] using he

/-- The view does not depend on J, even when the rule uses both exposed masks. -/
theorem rates : MaskRates (D.P p) D.atom (fun d => p.z d.1) := by
  intro j
  constructor
  · intro u v he
    exact congrArg (fun d => p.z d.1 j) (congrArg Prod.fst he)
  intro g hg
  have h (f : α) (J S T : Finset ι) (w : Model.Space ι Ω) :
      g (f,J,S,T,w) = g (f,∅,S,T,w) := hg _ _ rfl
  let score (f : α) := joint univ p.ρ (fun S T =>
    (D.branch f).P.E (fun w => g (f,∅,S,T,w)))
  have fixed (f : α) (J : Finset ι) (k : ℝ) :
      joint univ p.ρ (fun S T => (D.branch f).P.E (fun w => k*g (f,J,S,T,w))) =
      k * score f := by
    unfold joint score
    simp only [h,Law.E_mul,Masks.mixed_scale,joint]
  rw [D.P_E,D.P_E]
  refine D.W.E_congr fun f _ => ?_
  change ev univ (p.z f) (fun J => joint univ p.ρ (fun S T => (D.branch f).P.E
    (fun w => p.z f j * g (f,J,S,T,w)))) =
    ev univ (p.z f) (fun J => joint univ p.ρ (fun S T => (D.branch f).P.E
    (fun w => (if j ∈ J then 1 else 0) * g (f,J,S,T,w))))
  simp only [fixed,ev_const]
  rw [show (fun J : Finset ι => (if j ∈ J then (1:ℝ) else 0) * score f) =
      (fun J => score f * (if j ∈ J then 1 else 0)) by funext J; ring,
    Masks.ev_scale,active_ev _ _ (mem_univ j),mul_comm]

lemma scaled_loss (x : ℝ) : QGapFourth.loss x = 2 * log 2 * (1 - bh x / log 2) := by
  rw [QGapFourth.loss,bh,show (1-x)/2 = 1-((1+x)/2) by ring,binEntropy_one_sub,
    mul_assoc,mul_sub (log 2),mul_one,mul_div_cancel₀ _ (by positivity : 0 < log 2).ne']

variable [Nonempty ι]

/-- Evaluate any row statistic depending on the visible, recombined sample. -/
theorem rows_eval
    (g : α → Finset ι → Finset ι → Finset ι → ι → Model.Space ι Ω → ℝ) :
    (rows (D.P p) D.noise ι).E (fun u =>
      g u.2.1.1 u.2.1.2.1 u.2.1.2.2.1 u.2.1.2.2.2.1 u.1 (obs0 u.2)) =
    D.W.E (fun f => ev univ (p.z f) (fun J => joint univ p.ρ (fun S T =>
      ∑ i, (D.branch f).P.E (g f J S T i) / Fintype.card ι))) := by
  rw [rows,QGapFourth.Law.prodE,QGapFourth.Law.swap,QGapFourth.Law.prodE,D.P_E]
  refine D.W.E_congr fun f _ => ev_congr fun J => joint_congr fun S T => ?_
  let U := QGapFourth.Law.uniform ι
  have h := D.refresh f T (fun w => U.E (fun i => g f J S T i w))
  apply h.trans
  simp only [U,QGapFourth.Law.uniformE,Law.E,Law.raw,← mul_div_assoc,← sum_div,mul_sum]
  exact congrArg (· / (Fintype.card ι:ℝ)) sum_comm

lemma old_eval (g : α → ι → ℝ → ℝ) :
    (rows (D.P p) D.noise ι).E (fun u => g u.2.1.1 u.1 (D.m u)) =
    D.W.E (fun f => ev univ (p.z f) (fun J =>
      ∑ i, (D.branch f).P.E (fun w =>
        g f i ((D.branch f).P.bias (((D.branch f).Z ∅ J).cell w) ((D.branch f).x i))) /
          Fintype.card ι)) := by
  apply (D.rows_eval p (fun f J _ _ i w =>
    g f i ((D.branch f).P.bias (((D.branch f).Z ∅ J).cell w) ((D.branch f).x i)))).trans
  simp only [mixed_fixed p.hr]

theorem old_risk : risk (D.P p) D.noise D.m = D.M univ p.z := by
  apply (D.old_eval p (fun _ _ x => x^2)).trans
  unfold M
  refine D.W.E_congr fun f _ => ev_congr fun J => ?_
  simp only [pred,Model.H,erase_empty,card_univ,Law.pred2]

theorem rich_risk : risk (D.P p) D.noise D.n = D.rich univ p.ρ p.z := by
  apply (D.rows_eval p (fun f J S T i w =>
    ((D.branch f).P.bias (((D.branch f).Z (S.erase i) (J ∪ T)).cell w)
      ((D.branch f).x i))^2)).trans
  unfold rich
  refine D.W.E_congr fun f _ => ev_congr fun J => ?_
  simp only [Model.rich,pred,Model.H,card_univ,Law.pred2]

theorem old_loss :
    (rows (D.P p) D.noise ι).E (fun u => QGapFourth.loss (D.m u)) =
    2*log 2 * D.loss univ p.z := by
  apply (D.old_eval p (fun _ _ => QGapFourth.loss)).trans
  rw [loss,← D.W.E_mul]
  refine D.W.E_congr fun f _ => ?_
  rw [← Masks.ev_scale]
  refine ev_congr fun J => ?_
  rw [Model.symbolLoss_expectation,card_univ,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [scaled_loss,Law.E_mul,mul_div_assoc]

theorem budget10 {δ : ℝ} (hd : D.δ univ ≤ δ) :
    (rows (D.P p) D.noise ι).E (fun u => QGapFourth.loss (D.m u)) ≤
      2*log 2*δ + QGapFourth.loss D.γ * density (D.P p) D.atom := by
  rw [D.old_loss,D.density_eq,scaled_loss]
  have h := (le_add_of_nonneg_right (D.U_nn univ p.valid)).trans (D.budget univ p.valid)
  have h' := h.trans (add_le_add hd le_rfl)
  have hh := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2*log 2)
  unfold C at hh
  linarith only [hh]

theorem budget23 {δ : ℝ} (hd : D.δ univ ≤ δ) :
    (1-2*p.ρ) * risk (D.P p) D.noise D.n ≤
      2*log 2*δ + QGapFourth.loss D.γ * (density (D.P p) D.atom + 2*p.ρ) := by
  rw [D.rich_risk,D.density_eq,scaled_loss]
  exact (D.eq23 univ_nonempty p.hr p.small.le p.valid).trans
    (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) le_rfl)

/-- An actual weighted prediction score at mask rates z. -/
def weighted (s : Finset ι) (u z : α → ι → ℝ) :=
  D.W.E (fun f => ev s (z f) (fun J =>
    ∑ i ∈ s, u f i * (D.branch f).H s i ∅ J))

theorem weighted_risk (u : α → ι → ℝ) :
    (rows (D.P p) D.noise ι).E (fun v => u v.2.1.1 v.1 * (D.m v)^2) =
      D.weighted univ u p.z := by
  apply (D.old_eval p (fun f i x => u f i * x^2)).trans
  simp only [weighted,Model.H,Law.pred2,Law.E_mul,mul_div_assoc,card_univ]

#print axioms has_noise
#print axioms rates
#print axioms budget10
#print axioms budget23
#print axioms weighted_risk

end QGapNoise.Flagged
