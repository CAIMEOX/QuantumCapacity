import QGapPerfectTensor
import QGapPerfectPrice

/-!
# Exact contribution of the weak signals and both random masks

A physical pair contributes mutual information exactly when both endpoints
are kept. The two Bernoulli masks are averaged at their actual rates.
-/
open QGap.Resampling (Flags)
open Finset QGap.FlagBridge QGap.FlagBridge.Experiment QGap.Activity
open QGapSignals QGapMasks QGapNoise.Masks
noncomputable section
namespace QGap.Perfect

variable {ι K A : Type} [Fintype ι] [LinearOrder ι] [Fintype K] [Nonempty K] [Fintype A]
 (l : Levels) (p : Equiv.Perm ι) (tag : K → ι → A) (q : Probe (experiment l p tag))
 (s : Entropy) (hs : Agrees s q.H)

omit [Fintype ι] [LinearOrder ι] in
def pairOrder (p : Equiv.Perm ι) : Basis (ι ⊕ ι) ≃ Unit × (ι → PairIdx) where
  toFun r := ((),pairIndex p r)
  invFun x := Sum.elim (fun i => (x.2 i).1) (fun j => (x.2 (p.symm j)).2)
  left_inv r := by funext i; cases i <;> simp [pairIndex]
  right_inv x := by
    apply Prod.ext (Subsingleton.elim ..)
    funext i
    simp [pairIndex]

omit [LinearOrder ι] in
lemma indicator_sum (L : Finset ι) [DecidableEq ι] (z : ℝ) :
    (∑ i, if i ∈ L then z else 0) = L.card * z := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

lemma ev_sum (p : ι → ℝ) (g : Finset ι → ι → ℝ) :
    ev univ p (fun m => ∑ i, g m i) = ∑ i, ev univ p (fun m => g m i) := by
  simp only [ev,mul_sum]
  exact sum_comm

include hs

lemma actual_entropy (f : Flags ι) (L J : Finset ι) : q.Hsub f L J =
    ∑ i, s.bits (twoBlock q.t q.u l.γ (i ∈ L) (p i ∈ J)) := by
  unfold Probe.Hsub Probe.total
  rw [hs _ (reset_physical _ _ _ q.θ_range _)]
  refine s.tensor (pairOrder p) () _ _ (fun i => block_normal (q.θ_range (.inl i))
    (q.θ_range (.inr i)) _ _ _) ?_
  intro r c
  simpa only [Probe.total,pairOrder,Equiv.coe_fn_mk,true_and,ite_true,one_mul,twoBlock,Matrix.of_apply]
    using physical_pairs l p tag q f L J r c

lemma counted (f : Flags ι) (L J : Finset ι) :
    q.deficit f L J =
      ∑ i, (if i ∈ L then (1:ℝ) else 0) * (if p i ∈ J then 1 else 0) *
        pairInfo q.t q.u l.γ := by
  have ht : q.t ∈ Set.Icc (0:ℝ) 1 := ⟨q.ht.le,q.ht'.trans (by norm_num)⟩
  have hu : q.u ∈ Set.Icc (0:ℝ) 1 := ⟨q.hu.le,q.hu'.le.trans (by norm_num)⟩
  rw [Probe.deficit,actual_entropy l p tag q s hs]
  simp only [block_entropy s ht hu,sum_sub_distrib,sum_add_distrib,indicator_sum]
  rw [Equiv.sum_comp p (fun j => if j ∈ J then bitH q.u else 0),indicator_sum]
  ring

lemma noY (f : Flags ι) : q.DY f = 0 := by
  simp [Probe.DY,counted l p tag q s hs]

lemma after_left (f : Flags ι) (J : Finset ι) :
    q.Df f J = (experiment l p tag).τ * pairInfo q.t q.u l.γ *
      ∑ i, q.factorX f i * (if p i ∈ J then 1 else 0) := by
  unfold Probe.Df
  simp only [counted l p tag q s hs]
  rw [ev_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc, mul_comm (if _ ∈ _ then (1:ℝ) else 0) (_ * _)]
  rw [ev_scale,ev_one,Probe.activation]
  ring

lemma after_masks (f : Flags ι) :
    ev univ (rateOf f) (q.entropyGap f) =
      ev univ (rateOf f) (q.correction f) +
      (experiment l p tag).τ * pairInfo q.t q.u l.γ *
        ∑ i, q.factorX f i * rateOf f (p i) := by
  have h (J : Finset ι) : q.entropyGap f J = q.correction f J + q.Df f J := by
    rw [q.gap_fixed,Probe.L,mul_div_cancel₀ _ (mul_pos q.hτ q.bit_pos).ne',
      noY l p tag q s hs,sub_zero]
  simp_rw [show q.entropyGap f = _ from funext h,after_left l p tag q s hs]
  rw [QGapNoise.Masks.ev_add,ev_scale,ev_sum]
  simp only [ev_scale,ev_one]

lemma after_flags (B : ℝ) :
    q.adjusted B = B + (experiment l p tag).τ *
      (pairInfo q.t q.u l.γ - bitH q.t * l.γ^2) *
      ((experiment l p tag).totalRate + q.β * (experiment l p tag).totalCost) := by
  let e := experiment l p tag
  have h : q.averageGap = q.averageCorrection + e.τ * pairInfo q.t q.u l.γ *
      (e.totalRate + q.β * e.totalCost) := by
    change e.W.E (fun f => ev univ (rateOf f) (q.entropyGap f)) =
      e.W.E (fun f => ev univ (rateOf f) (q.correction f)) + _
    simp only [after_masks l p tag q s hs]
    unfold Probe.factorX
    rw [e.W.E_add,e.W.E_mul,matched_reward e p (v_matched l p tag) q.β]
  rw [Probe.adjusted,h]
  change B + (q.averageCorrection + e.τ * _ * _) - q.averageCorrection -
    e.τ * bitH q.t * l.γ^2 * _ = _
  unfold e
  ring

omit hs in
lemma cost_range :
    ((experiment l p tag).totalRate + q.β * (experiment l p tag).totalCost) ∈
      Set.Icc (0:ℝ) (2 * Fintype.card ι) := by
  let e := experiment l p tag
  rw [← matched_reward e p (v_matched l p tag) q.β]
  have hx (f : Flags ι) (i : ι) : (1+q.β*weightOf f i)*rateOf f (p i) ∈
      Set.Icc (0:ℝ) 2 := by
    have h := weight_bounds f i
    have hr := rate_bounds f (p i)
    have he := mul_nonneg q.hb.1 h.1
    have hu := (mul_le_of_le_one_left h.1 q.hb.2).trans h.2
    exact ⟨mul_nonneg (by linarith) (by linarith [hr.1]),
      (mul_le_of_le_one_right (by linarith : 0 ≤ 1+q.β*weightOf f i)
        (show rateOf f (p i) ≤ 1 by linarith [hr.2])).trans (by linarith)⟩
  refine ⟨e.W.E_nn fun f => sum_nonneg fun i _ => (hx f i).1,?_⟩
  apply le_trans _ (e.W.E_const _).le
  refine e.W.E_mono fun f _ => ?_
  simpa [mul_comm] using (sum_le_sum (s := univ) fun i _ => (hx f i).2)

theorem signal_loss (htu : q.t < q.u) (he : 0 ≤ remainder q.t q.u) (B : ℝ) :
    B - 2*(experiment l p tag).τ*bitH q.t*l.γ^2*remainder q.t q.u*Fintype.card ι ≤
    q.adjusted B := by
  have h₁ := pair_lower q.ht htu q.hu'
    (show |l.γ| ≤ 1 by rw [abs_of_nonneg l.γ_lo]; exact l.γ_hi.le)
  have hr := cost_range l p tag q
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ q.hτ.le) hr.1
  have h₃ := mul_le_mul_of_nonneg_left hr.2
    (mul_nonneg (mul_nonneg (mul_nonneg q.hτ.le q.bit_pos.le) (sq_nonneg l.γ)) he)
  rw [after_flags l p tag q s hs B]
  linarith only [h₂,h₃]

#print axioms counted
#print axioms after_flags
#print axioms signal_loss
end QGap.Perfect
