import QGapNoiseBudget

/-!
# Q8.3 and Q9. Unread entropy and the secant for the richer predictor

Both statements use exactly the finite mask mixture from (20). For (23)
the additional mask J may depend on the public flag, but is independent
of the two masks and the data conditional on that flag. In particular,
the entropy cost of J is charged only once, even when J and T overlap.
-/
open Finset Real QGapMasks
noncomputable section
namespace QGapNoise
variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι] [Fintype α]

namespace Masks
omit [Fintype ι]

lemma mixed_upper {s : Finset ι} {ρ k C : ℝ} (hρ : 0 < ρ) {F : Finset ι → ℝ}
    (h : ∀ x ∈ window ρ, k * avg s F x ≤ C) :
    k * mixed s ρ F ≤ C := by
  rw [mixed_eq,← mean_scale]
  exact (mean_mono hρ ((avg_cont s F).const_mul k) continuous_const h).trans_eq (mean_const hρ C)

lemma mixed_const {ρ : ℝ} (hρ : 0 < ρ) (s : Finset ι) (c : ℝ) :
    mixed s ρ (fun _ => c) = c := by
  rw [mixed_eq,show avg s (fun _ => c) = fun _ => c by funext; exact ev_const _ _ _,
    mean_const hρ]

lemma mixed_le {s : Finset ι} {ρ : ℝ} (hρ : 0 < ρ) (hs : 2*ρ ≤ 1) {F G : Finset ι → ℝ}
    (h : ∀ b ⊆ s, F b ≤ G b) : mixed s ρ F ≤ mixed s ρ G := by
  exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (h b (mem_powerset.mp hb))
    ((mixWt_distribution s hρ hs).1 b)

lemma mixed_scale (s : Finset ι) (ρ k : ℝ) (F : Finset ι → ℝ) :
    mixed s ρ (fun b => k * F b) = k * mixed s ρ F := by
  unfold mixed
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma mixed_affine {s : Finset ι} {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) (d : ℝ) :
    mixed s ρ (fun b => d + c * b.card) ≤ d + c * (s.card * (2*ρ)) := by
  rw [← one_mul (mixed _ _ _)]
  apply mixed_upper hρ
  intro x hx
  rw [one_mul,avg_add,avg_mul,avg_card,show avg s (fun _ => d) x = d from ev_const ..]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg _)) hc)

lemma win_unit {ρ x : ℝ} (hρ : 0 < ρ) (hs : 2*ρ ≤ 1) (hx : x ∈ window ρ) :
    x ∈ unitI := ⟨hρ.le.trans hx.1,hx.2.trans hs⟩

end Masks

namespace Model
variable (D : Model ι Ω)

omit [DecidableEq ι] [Fintype ι] in
lemma C_nn : 0 ≤ D.C := by
  exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < log 2)).mpr binEntropy_le_log_two)

lemma deficit_nn (s a b : Finset ι) : 0 ≤ D.G s a b := by
  induction a using Finset.induction_on with
  | empty => exact D.G_nn s b
  | @insert i a hi ih =>
    have he : D.P.cond (D.Z a b) (D.x i) ≤ log 2 := by
      apply le_trans _ (D.P.E_const (log 2)).le
      exact D.P.E_mono fun _ _ => binEntropy_le_log_two
    have hd : 0 ≤ diff (fun c => D.G s c b) i a := by
      rw [D.diff_X s b hi,D.P.H_add]
      exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity : 0 < log 2)).mpr he))
        (by positivity)
    exact ih.trans (sub_nonneg.mp hd)

lemma fixed_deriv {s b : Finset ι} (hb : b ⊆ s) {x : ℝ} (hx : x ∈ unitI) :
    avg s (fun a => pred s (D.H s) a b) x ≤
      2*log 2 * first s (fun a => D.G s a b) x := by
  have h := pred_entropy (s := s) (G := fun a _ => D.G s a b)
    (H := fun i a _ => D.H s i a b) (t := 2*log 2) hx
    (show (0:ℝ) ∈ unitI from ⟨le_rfl,zero_le_one⟩)
    (fun i hi a ha _ _ => D.hbit s i hi a ha b hb)
  have he : slice s (Function.swap (fun a (_ : Finset ι) => D.G s a b)) 0 =
      (fun a => D.G s a b) := by
    funext a
    rw [slice,avg_zero]
  rw [he] at h
  simpa only [pair,avg_zero,pred] using h

lemma fixed_secant {s b : Finset ι} (hb : b ⊆ s) {x ρ : ℝ}
    (hρ : 0 < ρ) (hs : 2*ρ ≤ 1) (hx : x ∈ window ρ) :
    (1-2*ρ) * avg s (fun a => pred s (D.H s) a b) x ≤
      2*log 2 * (D.G s s ∅ + D.C / s.card * b.card) := by
  have hx' := Masks.win_unit hρ hs hx
  have hg : 0 ≤ avg s (fun a => D.G s a b) x :=
    ev_nonneg (fun _ => hx') fun a _ => D.deficit_nn s a b
  have hp : 0 ≤ avg s (fun a => pred s (D.H s) a b) x := by
    apply ev_nonneg (fun _ => hx')
    intro a _
    refine sum_nonneg fun i _ => div_nonneg ?_ (by positivity)
    exact sum_nonneg fun w _ => mul_nonneg (D.P.nn _) (sq_nonneg _)
  have hu := secant_left (avg_convex s (D.hfX s b hb)) hx'
    (show (1:ℝ) ∈ unitI from ⟨zero_le_one,le_rfl⟩) hx'.2 (avg_deriv s _ x)
  rw [avg_one] at hu
  have hslope := hu.trans ((sub_le_self _ hg).trans (D.h1 le_rfl b hb))
  calc
    _ ≤ (1-x) * avg s (fun a => pred s (D.H s) a b) x :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hx.2 _) hp
    _ ≤ (1-x) * (2*log 2 * first s (fun a => D.G s a b) x) :=
      mul_le_mul_of_nonneg_left (D.fixed_deriv hb hx') (sub_nonneg.mpr hx'.2)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hslope (by positivity : 0 ≤ 2*log 2)]

/-- The leave-one-out predictor averaged over S,T at fixed extra mask J. -/
def rich (s : Finset ι) (ρ : ℝ) (J : Finset ι) :=
  joint s ρ (fun a b => pred s (D.H s) a (J ∪ b))

theorem rich_bound {s J : Finset ι} (hs : s.Nonempty) (hj : J ⊆ s) {ρ : ℝ}
    (hρ : 0 < ρ) (hr : 2*ρ ≤ 1) :
    (1-2*ρ) * D.rich s ρ J ≤
      2*log 2 * D.G s s ∅ + 2*log 2*D.C * (J.card / (s.card:ℝ) + 2*ρ) := by
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs.card_pos
  let k := 2*log 2*D.C / s.card
  let d := 2*log 2*D.G s s ∅ + k * J.card
  have hk : 0 ≤ k := div_nonneg (mul_nonneg (by positivity) D.C_nn) hn.le
  rw [rich,joint_flip,joint,← Masks.mixed_scale]
  apply le_trans _ ((Masks.mixed_affine (s := s) hρ hk d).trans ?_)
  · refine Masks.mixed_le hρ hr fun b hb => ?_
    apply Masks.mixed_upper hρ
    intro x hx
    apply (D.fixed_secant (union_subset hj hb) hρ hr hx).trans
    have hu : ((J ∪ b).card:ℝ) ≤ J.card + (b.card:ℝ) := by
      exact_mod_cast card_union_le J b
    calc
      _ = 2*log 2*D.G s s ∅ + k * (J ∪ b).card := by unfold k; ring
      _ ≤ _ := by unfold d; linarith only [mul_le_mul_of_nonneg_left hu hk]
  · apply le_of_eq
    unfold d k
    field_simp
    ring

end Model

namespace Flagged
variable (D : Flagged ι α Ω)

def rich (s : Finset ι) (ρ : ℝ) (z : α → ι → ℝ) :=
  D.W.E (fun f => ev s (z f) ((D.branch f).rich s ρ))

/-- The first inequality in (23), before the scalar expansion of C. -/
theorem eq23 {s : Finset ι} (hs : s.Nonempty) {ρ : ℝ}
    (hρ : 0 < ρ) (hr : 2*ρ ≤ 1) {z : α → ι → ℝ} (hz : ∀ f, Valid (z f)) :
    (1-2*ρ) * D.rich s ρ z ≤
    2*log 2 * D.δ s + 2*log 2*D.C * (frac s D.W.p z + 2*ρ) := by
  have he : frac s D.W.p z = D.W.E (fun f => (∑ i ∈ s, z f i) / s.card) := rfl
  rw [rich,δ,he,← D.W.E_const (2*ρ),← D.W.E_add,← D.W.E_mul,← D.W.E_mul,← D.W.E_mul,
    ← D.W.E_add]
  refine D.W.E_mono fun f _ => ?_
  rw [D.W.E_const,← Masks.ev_scale]
  apply (Masks.ev_le (hz f) (fun J hj => (D.branch f).rich_bound hs hj hρ hr)).trans
  rw [Masks.ev_add,ev_const,Masks.ev_scale,Masks.ev_add,ev_const,D.common]
  have hcard : ev s (z f) (fun b => b.card / (s.card:ℝ)) = (∑ i ∈ s, z f i) / s.card := by
    simp_rw [div_eq_mul_inv,mul_comm _ (s.card:ℝ)⁻¹]
    rw [Masks.ev_scale,Masks.ev_card]
  rw [hcard]


/-- Normalized entropy deficit of the rows that were not exposed. Given
the record (F', X_a, V_b), supplying all of X is equivalent to supplying
the remaining rows. This is a difference of joint entropies in bits. -/
def unread (s a b : Finset ι) :=
  D.W.E (fun f => ((s.card : ℝ) - a.card -
    ((D.branch f).P.H ((D.branch f).Z s b) - (D.branch f).P.H ((D.branch f).Z a b))) / s.card)

lemma unread_eq (s a b : Finset ι) :
    D.unread s a b = D.G s s b - D.G s a b := by
  rw [unread,G,G,← D.W.E_sub]
  refine D.W.E_congr fun f _ => ?_
  unfold Model.G
  ring

lemma unread_fixed (s a : Finset ι) {b : Finset ι} (hb : b ⊆ s) :
    D.unread s a b ≤ D.δ s + D.C / s.card * b.card := by
  rw [D.unread_eq]
  apply le_trans _ (D.h1 s b hb)
  exact sub_le_self _ (D.W.E_nn fun f => (D.branch f).deficit_nn ..)

/-- Q8.3. The *average* deficit in the same joint mask law as (20)
is bounded by z₀. It is not assumed to be small at every sampled record. -/
theorem unread_entropy {s : Finset ι} (hs : s.Nonempty) {ρ : ℝ}
    (hρ : 0 < ρ) (hr : 2*ρ ≤ 1) :
    joint s ρ (D.unread s) ≤ D.δ s + 2*ρ*D.C := by
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hc : 0 ≤ D.C :=
    sub_nonneg.mpr ((div_le_one (by positivity : 0 < log 2)).mpr binEntropy_le_log_two)
  unfold joint
  apply le_trans _ (Masks.mixed_const hρ s _).le
  refine Masks.mixed_le hρ hr fun a _ => ?_
  apply (Masks.mixed_le hρ hr (fun b hb => D.unread_fixed s a hb)).trans
  apply (Masks.mixed_affine hρ (div_nonneg hc hn.le) _).trans
  apply le_of_eq
  field_simp

end Flagged

#print axioms Model.fixed_secant
#print axioms Flagged.eq23
#print axioms Flagged.unread_entropy

end QGapNoise
