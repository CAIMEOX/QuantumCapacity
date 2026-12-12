import QGapNoise

/-!
# Q5, Q7–Q8.1. Flag-dependent masks and the classical entropy budget

Sample a flag f from an arbitrary finite law. Conditional on f, the
initial record and all input bits have an arbitrary finite joint law.
The readout channel has the same parameter in every branch. Given f,
the column mask is sampled independently of that joint law and of the
BSC noise, with arbitrary coordinate probabilities z f j.

In particular, the X entropy assumption below concerns an average over
flags. No single-flag lower bound on that entropy is required.
-/

open Finset Real QGapMasks
noncomputable section
namespace QGapNoise

variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι] [Fintype α]

namespace Model
variable (D : Model ι Ω)

/-- The per-symbol entropy deficits in (10), averaged over all conditioning
records, summed over X, and divided by N. -/
def symbolLoss (s b : Finset ι) := ∑ i ∈ s, diff (fun a => D.G s a b) i ∅

lemma symbolLoss_eq (s b : Finset ι) : D.symbolLoss s b =
    ∑ i ∈ s, (1 - D.P.cond (D.Z ∅ b) (D.x i) / log 2) / s.card := by
  refine sum_congr rfl fun i _ => ?_
  rw [D.diff_X s b (notMem_empty i),D.P.H_add]

lemma symbolLoss_expectation (s b : Finset ι) : D.symbolLoss s b =
    ∑ i ∈ s, D.P.E (fun w =>
      1 - bh (D.P.bias ((D.Z ∅ b).cell w) (D.x i)) / log 2) / s.card := by
  rw [D.symbolLoss_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [D.P.E_sub,D.P.E_const,Law.cond]
  simp only [Law.E,Law.raw,← mul_div_assoc,← sum_div]

lemma loss_grows (s a b : Finset ι) {i : ι} (hi : i ∉ a) :
    diff (fun c => D.G s c b) i ∅ ≤ diff (fun c => D.G s c b) i a := by
  induction a using Finset.induction_on with
  | empty => exact le_refl _
  | @insert j a _ ih =>
    obtain ⟨hij,hi'⟩ := not_or.mp (mt mem_insert.mpr hi)
    apply (ih hi').trans
    have h := D.diff2_X s b hi' hij
    exact sub_nonneg.mp (h.ge.trans' (div_nonneg (D.P.info_nn ..) (by positivity)))

lemma loss_chain (s b : Finset ι) :
    D.symbolLoss s b + D.G s ∅ b ≤ D.G s s b := by
  have chain (a : Finset ι) :
      ∑ i ∈ a, diff (fun c => D.G s c b) i ∅ + D.G s ∅ b ≤ D.G s a b := by
    induction a using Finset.induction_on with
    | empty => simp
    | @insert i a hi ih =>
      have h := D.loss_grows s a b hi
      rw [sum_insert hi]
      simp only [diff] at h ih ⊢
      linarith only [h,ih]
  exact chain s

lemma pred_le_loss (s b : Finset ι) :
    pred s (D.H s) ∅ b ≤ 2*log 2 * D.symbolLoss s b := by
  rw [pred,symbolLoss,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [erase_empty,D.diff_X s b (notMem_empty i),H,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (D.P.bit_pred ..) (by positivity)

lemma pred_nn (s b : Finset ι) : 0 ≤ pred s (D.H s) ∅ b := by
  refine sum_nonneg fun i _ => div_nonneg ?_ (by positivity)
  exact sum_nonneg fun w _ => mul_nonneg (D.P.nn _) (sq_nonneg _)

lemma G_nn (s b : Finset ι) : 0 ≤ D.G s ∅ b := by
  induction b using Finset.induction_on with
  | empty => simp [G]
  | @insert j b hj ih =>
    apply ih.trans
    have h : D.P.cond (D.Z ∅ b) (D.v j) ≤ log 2 := by
      apply le_trans _ (D.P.E_const (log 2)).le
      exact D.P.E_mono fun _ _ => binEntropy_le_log_two
    have hd : 0 ≤ diff (D.G s ∅) j b := by
      rw [D.diff_V s ∅ hj,D.P.H_add]
      exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity : 0 < log 2)).mpr h))
        (by positivity)
    exact sub_nonneg.mp hd

end Model

/-! Arbitrary Bernoulli masks, not restricted to uniform density. -/
namespace Masks
omit [Fintype ι]

lemma ev_card (s : Finset ι) (p : ι → ℝ) :
    ev s p (fun b => (b.card : ℝ)) = ∑ i ∈ s, p i := by
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | @insert i s hi ih =>
    have h : ev s p (fun b => ((insert i b).card : ℝ)) =
        ev s p (fun b => (b.card : ℝ)) + ev s p (fun _ => 1) := by
      unfold ev
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b hb => ?_
      simp [card_insert_of_notMem (notMem_mono (mem_powerset.mp hb) hi),mul_add]
    rw [ev_insert hi,h,ev_const,sum_insert hi,ih]
    ring

lemma ev_add (s : Finset ι) (p : ι → ℝ) (F G : Finset ι → ℝ) :
    ev s p (fun b => F b + G b) = ev s p F + ev s p G := by
  simp only [ev,mul_add,sum_add_distrib]

lemma ev_scale (s : Finset ι) (p : ι → ℝ) (k : ℝ) (F : Finset ι → ℝ) :
    ev s p (fun b => k * F b) = k * ev s p F := by
  unfold ev
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma ev_le {s : Finset ι} {p : ι → ℝ} (hp : Valid p) {F G : Finset ι → ℝ}
    (h : ∀ b ⊆ s, F b ≤ G b) : ev s p F ≤ ev s p G :=
  sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (h b (mem_powerset.mp hb)) (wt_nonneg hp _ _)

end Masks

namespace Law
variable (W : Law α)

lemma E_add (f g : α → ℝ) : W.E (fun a => f a + g a) = W.E f + W.E g := by
  simp only [E,raw,mul_add,sum_add_distrib]

lemma E_nn {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ W.E f :=
  sum_nonneg fun a _ => mul_nonneg (W.nn a) (h a)

omit [Fintype ι] [DecidableEq ι] in
lemma E_sum (s : Finset ι) (f : α → ι → ℝ) :
    W.E (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, W.E (fun a => f a i) := by
  simp only [E,raw,mul_sum]
  rw [sum_comm]

omit [Fintype ι] in
lemma E_ev (s : Finset ι) (p : ι → ℝ) (f : α → Finset ι → ℝ) :
    W.E (fun a => ev s p (f a)) = ev s p (fun b => W.E (fun a => f a b)) := by
  rw [ev]
  unfold ev
  rw [W.E_sum s.powerset (fun a b => wt s p b * f a b)]
  exact sum_congr rfl fun _ _ => W.E_mul _ _

end Law

/-- Disintegration by the public flag F. The base sample space may
contain the independent mask U, and its initial observation may record
U and the corresponding X-bits, as in F'. -/
structure Flagged (ι α Ω : Type*) [Fintype Ω] [Fintype α] where
  W : Law α
  branch : α → Model ι Ω
  γ : ℝ
  same : ∀ f, (branch f).γ = γ

namespace Flagged
variable (D : Flagged ι α Ω)

def C := 1 - bh D.γ / log 2
def δ (s : Finset ι) := D.W.E (fun f => (D.branch f).G s s ∅)
def G (s a b : Finset ι) := D.W.E (fun f => (D.branch f).G s a b)
def H (s : Finset ι) (i : ι) (a b : Finset ι) := D.W.E (fun f => (D.branch f).H s i a b)
def A (s a b : Finset ι) := D.W.E (fun f => (D.branch f).A s a b)
def B (s a b : Finset ι) := D.W.E (fun f => (D.branch f).B s a b)
def L (s a b : Finset ι) := D.W.E (fun f => (D.branch f).L s a b)

def M (s : Finset ι) (z : α → ι → ℝ) :=
  D.W.E (fun f => ev s (z f) (pred s ((D.branch f).H s) ∅))

def U (s : Finset ι) (z : α → ι → ℝ) :=
  D.W.E (fun f => ev s (z f) ((D.branch f).G s ∅))

def loss (s : Finset ι) (z : α → ι → ℝ) :=
  D.W.E (fun f => ev s (z f) ((D.branch f).symbolLoss s))

omit [Fintype ι] [DecidableEq ι] in
lemma common (f : α) : (D.branch f).C = D.C := by
  rw [Model.C,C,D.same]

lemma M_nn (s : Finset ι) {z : α → ι → ℝ} (hz : ∀ f, Valid (z f)) : 0 ≤ D.M s z :=
  D.W.E_nn (fun f => ev_nonneg (hz f) (fun b _ => (D.branch f).pred_nn s b))

lemma U_nn (s : Finset ι) {z : α → ι → ℝ} (hz : ∀ f, Valid (z f)) : 0 ≤ D.U s z :=
  D.W.E_nn (fun f => ev_nonneg (hz f) (fun b _ => (D.branch f).G_nn s b))

lemma M_loss (s : Finset ι) {z : α → ι → ℝ} (hz : ∀ f, Valid (z f)) :
    D.M s z ≤ 2 * log 2 * D.loss s z := by
  rw [M,loss,← D.W.E_mul]
  refine D.W.E_mono fun f _ => ?_
  rw [← Masks.ev_scale]
  exact Masks.ev_le (hz f) fun b _ => (D.branch f).pred_le_loss s b

/-- (10), with both conditional entropy inequalities and the actual
V-entropy deficit. The flag can affect all mask inclusion probabilities. -/
theorem budget (s : Finset ι) {z : α → ι → ℝ} (hz : ∀ f, Valid (z f)) :
    D.loss s z + D.U s z ≤ D.δ s + D.C * frac s D.W.p z := by
  have he : frac s D.W.p z = D.W.E (fun f => (∑ i ∈ s, z f i) / s.card) := rfl
  rw [loss,U,δ,he,← D.W.E_mul,← D.W.E_add,← D.W.E_add]
  refine D.W.E_mono fun f _ => ?_
  rw [← Masks.ev_add]
  have ha := (D.branch f).h1 (s := s) (δ := (D.branch f).G s s ∅) le_rfl
  apply (Masks.ev_le (hz f) (fun b hb => ((D.branch f).loss_chain s b).trans (ha b hb))).trans
  rw [Masks.ev_add,ev_const,Masks.ev_scale,Masks.ev_card,D.common]
  exact le_of_eq (by ring)

theorem h10 (s : Finset ι) (z : α → ι → ℝ) (hz : ∀ f, Valid (z f)) :
    0 ≤ D.M s z ∧ 0 ≤ D.U s z ∧
      D.M s z + 2*log 2*D.U s z ≤ 2*log 2*D.δ s + 2*log 2*D.C*frac s D.W.p z := by
  refine ⟨D.M_nn s hz,D.U_nn s hz,?_⟩
  have h := mul_le_mul_of_nonneg_left (D.budget s hz) (by positivity : 0 ≤ 2*log 2)
  linarith only [h,D.M_loss s hz]


/-! Constant-density masks commute with the flag average. -/
lemma linkM (s : Finset ι) (y : ℝ) :
    D.M s (fun _ _ => y) = pair s (pred s (D.H s)) 0 y := by
  rw [M,pair,avg_zero,avg,D.W.E_ev s (fun _ => y) (fun f => pred s ((D.branch f).H s) ∅)]
  apply congrArg (ev s (fun _ => y))
  funext b
  simp only [pred,H,erase_empty]
  exact D.W.E_sum s (fun f i => (D.branch f).H s i ∅ b)

lemma linkU (s : Finset ι) (y : ℝ) :
    D.U s (fun _ _ => y) = pair s (D.G s) 0 y := by
  rw [U,pair,avg_zero,avg]
  exact D.W.E_ev s (fun _ => y) (fun f => (D.branch f).G s ∅)

lemma hfX (s : Finset ι) : ∀ b ⊆ s, Supermod (fun a => D.G s a b) := by
  intro b hb a a'
  unfold G
  rw [← D.W.E_add,← D.W.E_add]
  exact D.W.E_mono fun f _ => (D.branch f).hfX s b hb a a'

lemma hfY (s : Finset ι) : ∀ a ⊆ s, Supermod (D.G s a) := by
  intro a ha b b'
  unfold G
  rw [← D.W.E_add,← D.W.E_add]
  exact D.W.E_mono fun f _ => (D.branch f).hfY s a ha b b'

lemma h1 (s : Finset ι) : ∀ b ⊆ s, D.G s s b ≤ D.δ s + (D.C / s.card) * b.card := by
  intro b hb
  rw [G,δ,← D.W.E_const (D.C / s.card * b.card),← D.W.E_add]
  refine D.W.E_mono fun f _ => ?_
  rw [← D.common f]
  exact (D.branch f).h1 le_rfl b hb

lemma hcond (s : Finset ι) : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ b ⊆ s, D.H s i ∅ b ≤ D.H s i a b :=
  fun i hi a ha b hb => D.W.E_mono fun f _ => (D.branch f).hcond s i hi a ha b hb

lemma hbit (s : Finset ι) : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ b ⊆ s,
    D.H s i a b ≤ 2*log 2 * (D.G s (insert i a) b - D.G s a b) := by
  intro i hi a ha b hb
  rw [H,G,G,← D.W.E_sub,← D.W.E_mul]
  exact D.W.E_mono fun f _ => (D.branch f).hbit s i hi a ha b hb

lemma hmono (s : Finset ι) : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ j ∈ s, ∀ b ⊆ s.erase j,
    0 ≤ diff (D.H s i a) j b := by
  intro i hi a ha j hj b hb
  rw [diff,H,H,← D.W.E_sub]
  exact D.W.E_nn fun f => (D.branch f).hmono s i hi a ha j hj b hb

omit [Fintype ι] in
lemma off_linear (W : Law α) (s : Finset ι) (F : α → Finset ι → ℝ) (a : Finset ι) :
    off s (fun b => W.E (fun f => F f b)) a = W.E (fun f => off s (F f) a) := by
  unfold off
  rw [W.E_sum s (fun f i => ∑ j ∈ s.erase i,
    if i ∈ a then 0 else if j ∈ a then 0 else diff (diff (F f) i) j a)]
  refine sum_congr rfl fun i _ => ?_
  rw [W.E_sum (s.erase i) (fun f j =>
    if i ∈ a then 0 else if j ∈ a then 0 else diff (diff (F f) i) j a)]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ a
  · simp [hi,W.E_const]
  by_cases hj : j ∈ a
  · simp [hj,hi,W.E_const]
  simp only [ite_eq_right hi,ite_eq_right hj,diff,Law.E_sub]

omit [Fintype ι] in
lemma gain_linear (W : Law α) (s : Finset ι) (F : α → ι → Finset ι → Finset ι → ℝ)
    (a b : Finset ι) :
    gain s (fun i a' b' => W.E (fun f => F f i a' b')) a b =
      W.E (fun f => gain s (F f) a b) := by
  unfold gain
  rw [W.E_sum s (fun f j => if j ∈ b then 0 else
    ∑ i ∈ s, if i ∈ a then 0 else diff (F f i (a.erase i)) j b)]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ b
  · simp [hj,W.E_const]
  simp only [ite_eq_right hj]
  rw [W.E_sum s (fun f i => if i ∈ a then 0 else diff (F f i (a.erase i)) j b)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ a
  · simp [hi,W.E_const]
  simp only [ite_eq_right hi,diff,Law.E_sub]

lemma hA (s : Finset ι) : ∀ a ⊆ s, ∀ b ⊆ s, D.A s a b ≤
    2 * off s (fun a' => D.G s a' b) a := by
  intro a ha b hb
  unfold G A
  rw [off_linear D.W s (fun f a' => (D.branch f).G s a' b),← D.W.E_mul]
  exact D.W.E_mono fun f _ => (D.branch f).hA s a ha b hb

lemma hB (s : Finset ι) : ∀ a ⊆ s, ∀ b ⊆ s, (D.γ^2)^2 * D.B s a b ≤
    2 * off s (D.G s a) b := by
  intro a ha b hb
  unfold G B
  rw [off_linear D.W s (fun f => (D.branch f).G s a),← D.W.E_mul,← D.W.E_mul]
  refine D.W.E_mono fun f _ => ?_
  rw [← D.same f]
  exact (D.branch f).hB s a ha b hb

lemma hL (s : Finset ι) : ∀ a ⊆ s, ∀ b ⊆ s, (1-D.γ^2) * gain s (D.H s) a b ≤
    D.γ^2 * D.L s a b := by
  intro a ha b hb
  unfold H L
  rw [gain_linear D.W s (fun f => (D.branch f).H s),← D.W.E_mul,← D.W.E_mul]
  refine D.W.E_mono fun f _ => ?_
  rw [← D.same f]
  exact (D.branch f).hL s a ha b hb


/-- A scalar bound for the range needed in Q7. Twice the natural-unit
entropy plus the indicated polynomial is convex on [1/4,3/4]. -/
private lemma corrected_curve :
    ConvexOn ℝ (Set.Icc (1/4:ℝ) (3/4))
      (fun p => 2 * binEntropy p + (2*p-1)^2 + (2*p-1)^4) := by
  let f' (p : ℝ) := 2 * (log (1-p) - log p) + 4*(2*p-1) + 8*(2*p-1)^3
  let f'' (p : ℝ) := 2 * (-1/(1-p) - 1/p) + 8 + 48*(2*p-1)^2
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := f') (f'' := f'')
    (by fun_prop) ?_ ?_ ?_
  · intro p hp
    rw [interior_Icc] at hp
    have h0 : 0 < p := by linarith [hp.1]
    have h1 : p < 1 := by linarith [hp.2]
    have h := (differentiableAt_binEntropy h0.ne' h1.ne).hasDerivAt
    rw [deriv_binEntropy] at h
    have hl := ((hasDerivAt_id' p).const_mul (2:ℝ)).sub_const 1
    have hd : HasDerivAt (fun x => 2 * binEntropy x + (2*x-1)^2 + (2*x-1)^4) (f' p) p := by
      convert (((h.const_mul 2).add (hl.pow 2)).add (hl.pow 4)) using 1
      unfold f'
      norm_num
      ring
    exact hd.hasDerivWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have h0 : 0 < p := by linarith [hp.1]
    have h1 : p < 1 := by linarith [hp.2]
    have h := hasDerivAt_id' p
    have l := ((h.const_sub 1).log (sub_pos.mpr h1).ne').sub (h.log h0.ne')
    have r := (h.const_mul (2:ℝ)).sub_const 1
    have hd : HasDerivAt f' (f'' p) p := by
      convert (((l.const_mul 2).add (r.const_mul 4)).add ((r.pow 3).const_mul 8)) using 1
      unfold f''
      norm_num
      ring
    exact hd.hasDerivWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have h0 : 0 < p := by linarith [hp.1]
    have h1 : 0 < 1-p := by linarith [hp.2]
    have hu : 0 ≤ 5 - 6*(2*p-1)^2 := by nlinarith [hp.1,hp.2]
    unfold f''
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (2*p-1)) hu]

lemma scalar {γ : ℝ} (hsmall : γ^2 ≤ 1/12) :
    2 * log 2 * (1 - bh γ / log 2) ≤ γ^2+(γ^2)^2 := by
  have h0 : -(1/2:ℝ) ≤ γ := by nlinarith
  have h1 : γ ≤ (1/2:ℝ) := by nlinarith
  have h := corrected_curve.2
    (show (1+γ)/2 ∈ Set.Icc (1/4:ℝ) (3/4) from ⟨by linarith,by linarith⟩)
    (show (1-γ)/2 ∈ Set.Icc (1/4:ℝ) (3/4) from ⟨by linarith,by linarith⟩)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2*((1+γ)/2)+1/2*((1-γ)/2) = (2:ℝ)⁻¹ by ring,binEntropy_two_inv,
    show (1-γ)/2 = 1-((1+γ)/2) by ring,binEntropy_one_sub] at h
  rw [mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ (by positivity : 0 < log 2).ne',bh]
  linarith only [h]

/-- End-to-end classical transfer for an arbitrary flag distribution.
Physical inputs are the supermodularity of the signal, (9), and the
high-score lower bound from (15). The X entropy deficit is computed on
the same conditional distributions used everywhere else. -/
theorem transfer {s : Finset ι} (hs : s.Nonempty)
    {ρ β : ℝ} (hρ : 0 < ρ) (hrho : 3*ρ ≤ 1/2)
    (hg : 0 < D.γ^2) (hsmall : D.γ^2 ≤ 1/12) (hδ : D.δ s ≤ 6*(D.γ^2)^3)
    (hβ : β ∈ Set.Icc 0 (D.γ^2))
    (F : α → Finset ι → ℝ) (hF : ∀ a, Supermod (F a))
    (r : α → ι → ℝ) (hr : ∀ a i, r a i ∈ Set.Icc (1/3 : ℝ) (2/3))
    (h9 : ∀ z, (∀ a, Valid (z a)) → signal s D.W.p F z ≤ (1+β)*D.M s z)
    (h15 : D.γ^2*frac s D.W.p r - (D.γ^2)^2 ≤ signal s D.W.p F r) :
    let K := 1024*(D.γ^2)^2
    joint s ρ (D.A s) ≤ 8*K/ρ^2 ∧ joint s ρ (D.B s) ≤ 8*K/ρ^2/(D.γ^2)^2 ∧
      1 - (4*ρ+D.γ^2+2*K/(ρ*D.γ^2)) ≤ joint s ρ (D.L s) :=
  mask_transfer hs hρ hrho (γ := D.γ) rfl hg hsmall Model.log_range hδ
    (C := D.C) (scalar hsmall) hβ D.W.nn D.W.total F hF r hr (D.M s) (D.U s)
    h9 (D.h10 s) h15 (D.G s) (D.H s) (D.A s) (D.B s) (D.L s)
    (fun y _ => D.linkM s y) (fun y _ => D.linkU s y)
    (D.hfX s) (D.hfY s) (D.h1 s) (D.hcond s) (D.hbit s)
    (D.hmono s) (D.hA s) (D.hB s) (D.hL s)

end Flagged

#print axioms Model.symbolLoss_expectation
#print axioms Flagged.budget
#print axioms Flagged.h10
#print axioms Flagged.scalar
#print axioms Flagged.transfer

end QGapNoise
