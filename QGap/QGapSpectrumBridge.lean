import QGapFourthBridgeView
import QGapCoupling

/-!
# The conditional spectrum and matching rule for a flagged experiment

All averaging is over the actual finite flag, mask, and BSC laws. Rounding
takes place on observation cells, so a single rule works throughout each
cell, including for observations of zero probability.
-/

open Finset QGapMasks QGapSpectrum
open scoped Classical
noncomputable section
namespace QGapNoise

variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι] [Fintype α]

namespace Law
variable (P : Law Ω)

/-- Zero-mass cells use the original law. Their contribution to all
quantities averaged over the observations vanishes. -/
private def restricted (c : Finset Ω) : QGapSpectrum.Law Ω :=
  if h : 0 < P.mass c then
    { wt := fun w => if w ∈ c then P.p w / P.mass c else 0
      nonneg := fun w => by
        split
        · exact div_nonneg (P.nn w) h.le
        · exact le_rfl
      mass := by
        rw [sum_ite_mem,univ_inter,← sum_div]
        exact div_self h.ne' }
  else ⟨P.p,P.nn,P.total⟩

private theorem restricted_avg {c : Finset Ω} (hc : 0 < P.mass c) (g : Ω → ℝ) :
    (P.restricted c).avg g = P.μ c g := by
  simp only [restricted,dite_eq_left hc,QGapSpectrum.Law.avg,ite_mul,zero_mul,
    div_mul_eq_mul_div,sum_ite_mem,univ_inter,μ,raw,sum_div]

private theorem restricted_cov {c : Finset Ω} (hc : 0 < P.mass c) (x y : Ω → Bool) :
    let ν := P.restricted c
    ν.avg (fun w => ν.centered (val x) w * ν.centered (val y) w) = P.cov c x y := by
  dsimp only
  rw [← QGapSpectrum.Law.cross_center]
  simp only [QGapSpectrum.Law.centered,sub_mul,QGapSpectrum.Law.avg_sub,
    QGapSpectrum.Law.avg_mul]
  simp only [P.restricted_avg hc,cov,bias]

private theorem entropy_pointwise (ν : QGapSpectrum.Law Ω) (X : Ω → ι → Bool) :
    QGapCoupling.entropy ν.toPredictor X =
      ν.avg (fun w => -Real.log (∑ u with X u = X w, ν.wt u)) / Real.log 2 := by
  unfold QGapCoupling.entropy QGapSpectrum.Law.avg
  congr 1
  rw [← sum_fiberwise univ X (fun w => ν.wt w * -Real.log (∑ u with X u = X w, ν.wt u)),
    ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  change -((∑ u with X u = b, ν.wt u) * Real.log (∑ u with X u = b, ν.wt u)) = _
  rw [sum_mul,← sum_neg_distrib]
  refine sum_congr rfl fun w hw => ?_
  rw [(mem_filter.mp hw).2,mul_neg]

omit [DecidableEq ι] in
private theorem restricted_mass {c : Finset Ω} (hc : 0 < P.mass c) (X : Ω → ι → Bool)
    (w : Ω) :
    ∑ u with X u = X w, (P.restricted c).wt u =
    P.mass (c.filter fun u => X u = X w) / P.mass c := by
  simp only [restricted,dite_eq_left hc,sum_ite_mem]
  rw [inter_comm,inter_filter,inter_univ,← sum_div]
  rfl

/-- The Shannon entropy of the word on each fiber, averaged over the
observations, equals the difference of two observation entropies. -/
private theorem entropy_refinement (Z Y : Obs Ω) (X : Ω → ι → Bool)
    (h : ∀ w, Y.cell w = (Z.cell w).filter (fun u => X u = X w)) :
    P.E (fun w => QGapCoupling.entropy (P.restricted (Z.cell w)).toPredictor X) =
      P.H Y - P.H Z := by
  let g := fun u => -Real.log (P.mass (Y.cell u) / P.mass (Z.cell u))
  have he : P.E (fun w => QGapCoupling.entropy (P.restricted (Z.cell w)).toPredictor X) =
      P.E (fun w => P.μ (Z.cell w) g / Real.log 2) := by
    refine P.E_congr fun w hw => ?_
    have hc := P.pos_cell Z hw
    rw [entropy_pointwise,P.restricted_avg hc]
    unfold μ raw
    congr 2
    refine sum_congr rfl fun u hu => ?_
    dsimp only [g]
    rw [P.restricted_mass hc X u]
    rw [h u,Z.same w u hu]
  have e : P.E g = P.E (fun w => -Real.log (P.mass (Y.cell w))) -
      P.E (fun w => -Real.log (P.mass (Z.cell w))) := by
    rw [← P.E_sub]
    refine P.E_congr fun w hw => ?_
    dsimp only [g]
    rw [Real.log_div (P.pos_cell Y hw).ne' (P.pos_cell Z hw).ne']
    ring
  have div (f : Ω → ℝ) (b : ℝ) : P.E (fun w => f w / b) = P.E f / b := by
    simp only [E,raw,sum_div,mul_div_assoc]
  rw [he,div,P.tower,e,sub_div,H,H]

end Law

namespace Model
variable (D : Model ι Ω)

/-- Both rows and columns are indexed by complements of their observed masks. -/
private abbrev Free (s : Finset ι) := {i : ι // i ∉ s}

private def spectrum (a b : Finset ι) (c : Finset (Space ι Ω)) :
    Slice (Space ι Ω) (Free a) (Free b) where
  μ := D.P.restricted c
  original w i := val (D.x i) w
  Y j := val (D.y j)
  hx w i := by unfold val spin; split <;> simp
  hy j w := by unfold val spin; split <;> simp

private theorem spectrum_bits (a b : Finset ι) (c : Finset (Space ι Ω)) :
    (D.spectrum a b c).bits = fun w (i : Free a) => D.x i.val w := by
  funext w i
  cases h : D.x i w <;> norm_num [Slice.bits,spectrum,val,spin,h]

private theorem refine_rows (a b : Finset ι) (w : Space ι Ω) :
    (D.Z univ b).cell w =
      ((D.Z a b).cell w).filter (fun u => (fun i : Free a => D.x i.val u) =
        fun (i : Free a) => D.x i.val w) := by
  ext u
  simp only [Z,mem_filter,mem_univ,true_and,forall_const,funext_iff]
  constructor
  · rintro ⟨h,hx,hv⟩
    exact ⟨⟨h,fun i _ => hx i,hv⟩,fun i => hx i⟩
  · rintro ⟨⟨h,hx,hv⟩,hy⟩
    refine ⟨h,fun i => ?_,hv⟩
    by_cases hi : i ∈ a
    · exact hx i hi
    · exact hy ⟨i,hi⟩

private theorem free_size (s : Finset ι) :
    (Fintype.card (Free s) : ℝ) = (Fintype.card ι : ℝ) - s.card := by
  have h := Fintype.card_subtype_compl (fun i => i ∈ s)
  rw [Fintype.card_coe] at h
  rw [h,Nat.cast_sub (card_le_univ _)]

private theorem spectrum_deficit (a b : Finset ι) :
    D.P.E (fun w => (D.spectrum a b ((D.Z a b).cell w)).bitDeficit) =
      (Fintype.card ι : ℝ) - a.card -
        (D.P.H (D.Z univ b) - D.P.H (D.Z a b)) := by
  simp only [Slice.bitDeficit,spectrum_bits,Law.E_sub,Law.E_const,free_size]
  congr 1
  exact D.P.entropy_refinement (D.Z a b) (D.Z univ b)
    (fun w (i : Free a) => D.x i.val w) (D.refine_rows a b)

private theorem free_sum (s : Finset ι) (f : ι → ℝ) :
    ∑ i : Free s, f i.val = ∑ i, if i ∈ s then 0 else f i := by
  rw [← sum_subtype (univ.filter fun i => i ∉ s) (fun i => by simp) f,sum_filter]
  simp only [ite_not]

private theorem free_off (s : Finset ι) (f : ι → ι → ℝ) :
    (∑ i : Free s, ∑ j : Free s, if j.val = i.val then 0 else f i.val j.val) =
      ∑ i, ∑ j ∈ univ.erase i, if i ∈ s then 0 else if j ∈ s then 0 else f i j := by
  have hs (i : Free s) := free_sum s (fun j => if j = i.val then 0 else f i.val j)
  simp_rw [hs]
  rw [free_sum s (fun i => ∑ j, if j ∈ s then 0 else if j = i then 0 else f i j)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi]
  rw [← filter_ne',sum_filter]
  refine (ite_eq_right hi).trans ?_
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [hi,h]

private theorem spectrum_off {s : Finset ι} (Z : Obs (Space ι Ω)) (x : ι → Space ι Ω → Bool)
    (M : Space ι Ω → Matrix (Free s) (Free s) ℝ)
    (hM : ∀ w, 0 < D.P.p w → ∀ i j, M w i j = D.P.cov (Z.cell w) (x i) (x j)) :
    D.P.E (fun w => f2 (QGapSpectrum.off (M w))) =
      ∑ i, ∑ j ∈ univ.erase i, if i ∈ s then 0 else if j ∈ s then 0 else
        D.P.cov2 Z (x i) (x j) := by
  rw [← free_off s (fun i j => D.P.cov2 Z (x i) (x j))]
  have he : D.P.E (fun w => f2 (QGapSpectrum.off (M w))) =
      D.P.E (fun w => ∑ i : Free s, ∑ j : Free s,
        if j.val = i.val then 0 else D.P.cov (Z.cell w) (x i) (x j) ^ 2) := by
    refine D.P.E_congr fun w hw => ?_
    rw [f2_eq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · simp [QGapSpectrum.off,h]
    · have h' : j.val ≠ i.val := fun e => h (Subtype.ext e)
      simp [QGapSpectrum.off,Matrix.diagonal_apply_ne _ (Ne.symm h),h',hM w hw]
  rw [he,D.P.E_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [D.P.E_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j.val = i.val <;> simp only [h,ite_true,ite_false,D.P.E_const,Law.cov2]

private theorem spectrum_A (a b : Finset ι) :
    D.P.E (fun w => f2 (QGapSpectrum.off (D.spectrum a b ((D.Z a b).cell w)).A)) /
      Fintype.card ι ≤ D.A univ a b := by
  have h := D.spectrum_off (s := a) (D.Z a b) D.x
    (fun w => (D.spectrum a b ((D.Z a b).cell w)).A)
    (fun w hw i j => by
      rw [Slice.A_entry]
      exact D.P.restricted_cov (D.P.pos_cell _ hw) (D.x i) (D.x j))
  rw [h,A,card_univ,sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [sum_div]
  refine sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hn : 0 ≤ D.P.cov2 (D.Z a b) (D.x i) (D.x j) := D.P.E_nn fun _ => sq_nonneg _
  split
  · exact hn
  split
  · exact hn
  · exact le_rfl

private theorem spectrum_B (a b : Finset ι) :
    D.P.E (fun w => f2 (QGapSpectrum.off (D.spectrum a b ((D.Z a b).cell w)).B)) /
      Fintype.card ι = D.B univ a b := by
  have h := D.spectrum_off (s := b) (D.Z a b) D.y
    (fun w => (D.spectrum a b ((D.Z a b).cell w)).B)
    (fun w hw i j => by
      rw [Slice.B_entry]
      exact D.P.restricted_cov (D.P.pos_cell _ hw) (D.y i) (D.y j))
  rw [h,B,card_univ]
  simp only [sum_div,ite_div,zero_div]

private theorem spectrum_L (a b : Finset ι) :
    D.P.E (fun w => f2 (D.spectrum a b ((D.Z a b).cell w)).L) /
      Fintype.card ι = D.L univ a b := by
  have he : D.P.E (fun w => f2 (D.spectrum a b ((D.Z a b).cell w)).L) =
      D.P.E (fun w => ∑ j : Free b, ∑ i : Free a,
        D.P.cov ((D.Z a b).cell w) (D.x i) (D.y j) ^ 2) := by
    refine D.P.E_congr fun w hw => ?_
    rw [f2_eq,sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [Slice.L_entry]
    exact congrArg (· ^ 2) (D.P.restricted_cov (D.P.pos_cell _ hw) (D.x i) (D.y j))
  rw [he,D.P.E_sum,L,card_univ]
  simp_rw [D.P.E_sum]
  change (∑ j : Free b, ∑ i : Free a, D.P.cov2 (D.Z a b) (D.x i) (D.y j)) /
    (Fintype.card ι : ℝ) = _
  rw [free_sum b (fun j => ∑ i : Free a, D.P.cov2 (D.Z a b) (D.x i) (D.y j)),sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ b
  · simp [hj]
  rw [ite_eq_right hj,ite_eq_right hj,
    free_sum a (fun i => D.P.cov2 (D.Z a b) (D.x i) (D.y j)),sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ a
  · rw [ite_eq_left hi,D.X_read b hi]
  · rw [ite_eq_right hi]

end Model

namespace Flagged
variable (D : Flagged ι α Ω)
open Model

private abbrev Record (ι α Ω : Type*) :=
  Finset ι × Finset ι × α × Finset (Space ι Ω)

private abbrev record (a b : Finset ι) (f : α) (w : Space ι Ω) : Record ι α Ω :=
  (a,b,f,((D.branch f).Z a b).cell w)

private def wt (ρ : ℝ) (z : Record ι α Ω) : ℝ :=
  let d := D.branch z.2.2.1
  mixWt univ ρ z.1 * (mixWt univ ρ z.2.1 * (D.W.p z.2.2.1 *
    ∑ w with (d.Z z.1 z.2.1).cell w = z.2.2.2, d.P.p w))

private theorem weights_sum (ρ : ℝ) (g : Record ι α Ω → ℝ) :
    ∑ z, D.wt ρ z * g z =
      joint univ ρ (fun a b => D.W.E (fun f =>
        (D.branch f).P.E (fun w => g (D.record a b f w)))) := by
  conv_lhs => simp only [Fintype.sum_prod_type]
  simp only [joint,mixed,powerset_univ,Law.E,Law.raw]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_fiberwise univ ((D.branch f).Z a b).cell
    (fun w => (D.branch f).P.p w * g (D.record a b f w)),mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [wt,mul_assoc]
  congr 3
  rw [sum_mul]
  refine sum_congr rfl fun w hw => ?_
  simp only [record,(mem_filter.mp hw).2]

variable {ρ : ℝ}
private def records (hρ : 0 < ρ) (hr : 2*ρ ≤ 1) : QGapSpectrum.Law (Record ι α Ω) where
  wt := D.wt ρ
  nonneg z := by
    have hm := (mixWt_distribution (univ : Finset ι) hρ hr).1
    exact mul_nonneg (hm _) (mul_nonneg (hm _) (mul_nonneg (D.W.nn _)
      (sum_nonneg fun _ _ => (D.branch _).P.nn _)))
  mass := by
    simpa only [mul_one,Law.E_const,joint,Masks.mixed_const hρ] using
      D.weights_sum ρ (fun _ => 1)

private def slices (z : Record ι α Ω) :
    Slice (Space ι Ω) (Free z.1) (Free z.2.1) :=
  (D.branch z.2.2.1).spectrum z.1 z.2.1 z.2.2.2

private theorem normalized (hρ : 0 < ρ) (hr : 2*ρ ≤ 1) (g : Record ι α Ω → ℝ) :
    (D.records hρ hr).avg g / Fintype.card ι =
      joint univ ρ (fun a b => D.W.E (fun f =>
        (D.branch f).P.E (fun w => g (D.record a b f w)) / Fintype.card ι)) := by
  rw [QGapSpectrum.Law.avg,records]
  dsimp only
  rw [D.weights_sum]
  simp only [joint,mixed,Law.E,Law.raw,sum_div,mul_div_assoc]

private theorem masks_bound (hρ : 0 < ρ) (hr : 2*ρ ≤ 1) :
    (D.records hρ hr).avg (fun z => (Fintype.card ι : ℝ) - Fintype.card (Free z.2.1)) ≤
      2*ρ*Fintype.card ι := by
  rw [QGapSpectrum.Law.avg,records]
  dsimp only
  rw [D.weights_sum]
  simp only [joint,record]
  simp only [free_size,sub_sub_cancel,Law.E_const,Masks.mixed_const hρ]
  have h := Masks.mixed_affine (s := (univ : Finset ι)) hρ (zero_le_one' ℝ) 0
  rw [mul_comm (2*ρ)]
  simpa only [zero_add,one_mul,card_univ] using h

private theorem spectrum_bounds (hρ : 0 < ρ) (hr : 2*ρ ≤ 1) :
    let ν := D.records hρ hr
    let N : ℝ := Fintype.card ι
    ν.avg (fun z => f2 (QGapSpectrum.off (D.slices z).A)) / N ≤ joint univ ρ (D.A univ) ∧
    ν.avg (fun z => f2 (QGapSpectrum.off (D.slices z).B)) / N = joint univ ρ (D.B univ) ∧
    ν.avg (fun z => f2 (D.slices z).L) / N = joint univ ρ (D.L univ) ∧
    ν.avg (fun z => (D.slices z).bitDeficit) / N = joint univ ρ (D.unread univ) := by
  dsimp only
  simp only [D.normalized,record,slices]
  refine ⟨?_,?_,?_,?_⟩
  · refine Masks.mixed_le hρ hr fun a _ => Masks.mixed_le hρ hr fun b _ =>
      D.W.E_mono fun f _ => (D.branch f).spectrum_A a b
  · unfold B
    simp only [Model.spectrum_B]
  · unfold L
    simp only [Model.spectrum_L]
  · unfold unread
    simp only [Model.spectrum_deficit,card_univ]

end Flagged

namespace Matching
open Model QGapFourth

variable {a b : Finset ι} {K : ℝ} (t : Correspondence (Free a) (Free b) K)

private abbrev Kept := {j // t.keep j}

private def col (j : Kept t) : ι := j.val.val

private theorem col_inj : Function.Injective (col t) := by
  intro j k h
  exact Subtype.ext (Subtype.ext h)

private def chooseCol (j : ι) := ∃ k : Kept t, col t k = j

private def select : Pick ι :=
  letI := t.dec
  { keep := univ.image (col t)
    row j := if h : chooseCol t j then (t.pick (Classical.choose h)).val else j
    sign j := if h : chooseCol t j then t.a (Classical.choose h) else 1 }

private theorem select_action (k : Kept t) :
    (select t).row (col t k) = (t.pick k).val ∧ (select t).sign (col t k) = t.a k := by
  have h : chooseCol t (col t k) := ⟨k,rfl⟩
  have e : Classical.choose h = k := col_inj t (Classical.choose_spec h)
  simp only [select,dite_eq_left h,e,and_self]

private theorem select_mem (j : ι) (h : j ∈ (select t).keep) :
    ∃ k : Kept t, col t k = j := by
  let _ := t.dec
  obtain ⟨k,_,e⟩ := mem_image.mp h
  exact ⟨k,e⟩

private theorem select_count (hK : 0 ≤ K) (i : ι) :
    (((select t).keep.filter (fun j => (select t).row j = i)).card : ℝ) ≤ 4*K := by
  let _ := t.dec
  have h : ((select t).keep.filter (fun j => (select t).row j = i)).card =
      (univ.filter fun k : Kept t => (t.pick k).val = i).card := by
    rw [card_filter,card_filter]
    change (∑ j ∈ univ.image (col t), if (select t).row j = i then 1 else 0) = _
    rw [sum_image (col_inj t).injOn]
    exact sum_congr rfl fun k _ => by rw [(select_action t k).1]
  rw [h]
  by_cases hi : i ∈ a
  · have he : (univ.filter fun k : Kept t => (t.pick k).val = i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      exact (t.pick k).property (by rw [(mem_filter.mp hk).2]; exact hi)
    rw [he,card_empty,Nat.cast_zero]
    positivity
  · have he : (univ.filter fun k : Kept t => (t.pick k).val = i) =
        univ.filter fun k : Kept t => t.pick k = (⟨i,hi⟩ : Free a) := by
      ext k
      simp only [mem_filter,Subtype.ext_iff]
    rw [he]
    exact t.count ⟨i,hi⟩

private theorem select_valid {D : Type*} {d : Data ι D} {R : Rule ι D} (hK : 0 ≤ K)
    (ha : d.S = a) (hb : d.T = b) (he : R d.view = select t) :
    d.Valid R K := by
  constructor
  · rw [he,hb]
    intro j hj
    obtain ⟨k,rfl⟩ := select_mem t j hj
    exact k.val.property
  · rw [he,ha]
    intro j hj
    obtain ⟨k,rfl⟩ := select_mem t j hj
    rw [(select_action t k).1]
    exact (t.pick k).property
  · rw [he]
    intro j hj
    obtain ⟨k,rfl⟩ := select_mem t j hj
    rw [(select_action t k).2]
    rcases t.signs k with e | e <;> rw [e] <;> norm_num
  · rw [he]
    exact select_count t hK

private def charge (q : Pick ι) (X Y : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) - q.keep.card +
    ∑ j ∈ q.keep, err (X (q.row j)) (q.sign j * Y j)

private theorem charge_cost {D : Type*} (d : Data ι D) (R : Rule ι D) :
    charge (R d.view) d.X d.Y = d.cost R := rfl

private theorem swap_error (x y s : ℝ) (hs : s = 1 ∨ s = -1) :
    err x (s*y) = QGapPredictor.loss y (s*x) := by
  rcases hs with rfl | rfl
  · simp [err,QGapPredictor.loss,eq_comm]
  · have he : x = -y ↔ y = -x := by constructor <;> intro h <;> linarith
    simp only [err,QGapPredictor.loss,neg_one_mul,he]

private theorem mean_charge (D : Model ι Ω) (c : Finset (Space ι Ω)) :
    (D.spectrum a b c).μ.avg (fun w => charge (select t)
      (fun i => val (D.x i) w) (fun j => val (D.y j) w)) =
      t.total (D.spectrum a b c) (Fintype.card ι) := by
  let _ := t.dec
  let ν := (D.spectrum a b c).μ
  have he (w : Space ι Ω) :
      charge (select t) (fun i => val (D.x i) w) (fun j => val (D.y j) w) =
        (Fintype.card ι : ℝ) - Fintype.card (Kept t) +
          ∑ k : Kept t, QGapPredictor.loss (val (D.y (col t k)) w)
            (t.a k * val (D.x (t.pick k)) w) := by
    have hk : (select t).keep = univ.image (col t) := rfl
    rw [charge,hk,card_image_of_injective _ (col_inj t),card_univ,sum_image (col_inj t).injOn]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [(select_action t k).1,(select_action t k).2]
    exact swap_error _ _ _ (t.signs k)
  simp only [he,QGapSpectrum.Law.avg_add,QGapSpectrum.Law.avg_const]
  congr 1
  exact ν.toPredictor.avg_sum (fun k : Kept t => fun w =>
    QGapPredictor.loss (val (D.y (col t k)) w) (t.a k * val (D.x (t.pick k)) w))

end Matching

namespace Flagged
open Model Matching QGapFourth
variable (D : Flagged ι α Ω)

/-- Reconstruct the cell from the Q9 view. In particular, none of the
unread noisy symbols is available to the selector. -/
private def parse (v : View ι (α × Finset Ω)) : Record ι α Ω :=
  let d := D.branch v.1.1
  (v.2.1,v.2.2.1,v.1.1,univ.filter fun u =>
    u.1 ∈ v.1.2 ∧ (∀ i ∈ v.2.1, val (d.x i) u = v.2.2.2.1 i) ∧
      (∀ j ∈ v.2.2.1, val (d.v j) u = v.2.2.2.2 j))

private theorem spin_inj (x y : Bool) : spin x = spin y ↔ x = y := by
  cases x <;> cases y <;> norm_num [spin]

private theorem parse_view (f : α) (a b : Finset ι) (w : Space ι Ω) :
    D.parse (D.data f a b ∅ w).view = D.record a b f w := by
  simp only [parse,Data.view,data,record,Z]
  refine congrArg (fun c => (a,b,f,c)) ?_
  refine Finset.ext fun u => ?_
  constructor
  · intro hu
    obtain ⟨_,h,hx,hv⟩ := Finset.mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_univ _,h,fun i hi => ?_,fun j hj => ?_⟩
    · simpa only [Data.masked,ite_eq_left hi,val,spin_inj] using hx i hi
    · simpa only [Data.masked,ite_eq_left hj,val,spin_inj] using hv j hj
  · intro hu
    obtain ⟨_,h,hx,hv⟩ := Finset.mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_univ _,h,fun i hi => ?_,fun j hj => ?_⟩
    · simp only [Data.masked,ite_eq_left hi,val,hx i hi]
    · simp only [Data.masked,ite_eq_left hj,val,hv j hj]

variable {K : ℝ} (t : ∀ z : Record ι α Ω, Correspondence (Free z.1) (Free z.2.1) K)

private def rule : Rule ι (α × Finset Ω) := fun v => select (t (D.parse v))

private theorem rule_valid (hK : 0 ≤ K) (f : α) (a b : Finset ι) (w : Space ι Ω) :
    (D.data f a b ∅ w).Valid (D.rule t) K := by
  refine select_valid (t (D.record a b f w)) hK rfl rfl ?_
  unfold rule
  rw [D.parse_view]

private theorem rule_cost (f : α) (a b : Finset ι) :
    (D.branch f).P.E (fun w => (D.data f a b ∅ w).cost (D.rule t)) =
      (D.branch f).P.E (fun w =>
        (t (D.record a b f w)).total (D.slices (D.record a b f w)) (Fintype.card ι)) := by
  let d := D.branch f
  rw [← d.P.tower (d.Z a b)]
  refine d.P.E_congr fun w hw => ?_
  let c := (d.Z a b).cell w
  change d.P.μ c _ = (t (D.record a b f w)).total (d.spectrum a b c) _
  rw [← mean_charge (t (D.record a b f w)) d c]
  change _ = (d.P.restricted c).avg _
  rw [d.P.restricted_avg (d.P.pos_cell (d.Z a b) hw)]
  unfold Law.μ Law.raw
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have he : D.record a b f u = D.record a b f w := by
    unfold record
    rw [(d.Z a b).same w u hu]
  dsimp only
  rw [← charge_cost]
  unfold rule
  rw [D.parse_view,he]
  rfl

private theorem joint_swap (ρ : ℝ) (F : α → Finset ι → Finset ι → ℝ) :
    D.W.E (fun f => joint univ ρ (F f)) =
      joint univ ρ (fun a b => D.W.E (fun f => F f a b)) := by
  simp only [joint,mixed,Law.E_sum,Law.E_mul]

private theorem rule_penalty {ρ : ℝ} (hρ : 0 < ρ) (hr : 2*ρ ≤ 1) :
    D.W.E (fun f => joint univ ρ (fun a b =>
      (D.branch f).P.E (fun w => (D.data f a b ∅ w).penalty (D.rule t)))) =
      (D.records hρ hr).avg (fun z => (t z).total (D.slices z) (Fintype.card ι)) /
        Fintype.card ι := by
  have div (P : QGapNoise.Law (Space ι Ω)) (g : Space ι Ω → ℝ) (b : ℝ) :
      P.E (fun w => g w / b) = P.E g / b := by
    simp only [Law.E,Law.raw,sum_div,mul_div_assoc]
  rw [D.normalized,D.joint_swap]
  simp only [Data.penalty,div,D.rule_cost]

/-- The constant in (21), before substituting the three concrete bounds (20). -/
def spectralFee (ρ γ U_A U_B E_L z₀ : ℝ) : ℝ :=
  let K := (1+ρ)/√γ
  let w₀ := √(Real.log 2*z₀/2)
  let D := 2*(D₀ ρ γ U_A U_B E_L+ρ) + 4*K*(4*w₀ + 2*Real.log 2*z₀)
  2*ρ + 10000*D + 4*√D + 4*K*w₀

variable [Nonempty ι]

/-- The only inputs to the spectral step are the three normalized
inequalities (20) and an upper bound Δ on the flagged deficit. -/
theorem match_of_spectrum {ρ Δ U_A U_B E_L : ℝ}
    (hρ : 0 < ρ) (hr : 2*ρ ≤ 1) (hg : 0 < D.γ) (hδ : D.δ univ ≤ Δ)
    (he : 0 ≤ E_L)
    (ha : joint univ ρ (D.A univ) ≤ U_A)
    (hb : joint univ ρ (D.B univ) ≤ U_B)
    (hl : 1-E_L ≤ joint univ ρ (D.L univ)) :
    ∃ R, D.Match ρ (spectralFee ρ D.γ U_A U_B E_L (Δ+2*ρ*D.C)) ((1+ρ)/√D.γ) R := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs (a : Finset ι) : (Fintype.card (Free a) : ℝ) ≤ Fintype.card ι := by
    rw [free_size]
    exact sub_le_self _ (Nat.cast_nonneg _)
  obtain ⟨hA,hB,hL,hX⟩ := D.spectrum_bounds hρ hr
  have hU := D.unread_entropy (s := univ) univ_nonempty hρ hr
  have hz := hX.le.trans (hU.trans (add_le_add_left hδ _))
  have hL' := (le_div_iff₀ hn).mp (hl.trans hL.ge)
  rw [mul_comm] at hL'
  obtain ⟨p,hp⟩ := round_spectrum_entropy (D.records hρ hr) D.slices
    (U_A := U_A) (U_B := U_B) (z₀ := Δ+2*ρ*D.C) hn hρ (by linarith) hg he
    (fun z => hs z.2.1) (fun z => hs z.1)
    ((div_le_iff₀ hn).mp (hA.trans ha)) ((div_le_iff₀ hn).mp (hB.le.trans hb))
    hL' (D.masks_bound hρ hr) ((div_le_iff₀ hn).mp hz)
  exact ⟨D.rule p,D.rule_valid p (by positivity),(D.rule_penalty p hρ hr).le.trans hp⟩

/-- The explicit Q8 budget at the parameters of (20) and (21). -/
def roundFee (ρ γ z₀ : ℝ) : ℝ :=
  let K₀ := 1024*(γ^2)^2
  let U_A := 8*K₀/ρ^2
  let U_B := U_A/(γ^2)^2
  let E_L := 4*ρ+γ^2+2*K₀/(ρ*γ^2)
  spectralFee ρ γ U_A U_B E_L z₀

/-- Q8.1–Q8.3 in the original flagged experiment. The same rule is used
for all later masks J and depends only on the actual Q9 view. -/
theorem match_of_transfer {ρ β Δ : ℝ}
    (hρ : 0 < ρ) (hr : 3*ρ ≤ 1/2)
    (hg : 0 < D.γ) (hsmall : D.γ^2 ≤ 1/12)
    (hδ : D.δ univ ≤ Δ) (hΔ : Δ ≤ 6*(D.γ^2)^3)
    (hβ : β ∈ Set.Icc 0 (D.γ^2))
    (F : α → Finset ι → ℝ) (hF : ∀ f, Supermod (F f))
    (r : α → ι → ℝ) (hrate : ∀ f i, r f i ∈ Set.Icc (1/3 : ℝ) (2/3))
    (h9 : ∀ z, (∀ f, QGapMasks.Valid (z f)) →
      QGapMasks.signal univ D.W.p F z ≤ (1+β)*D.M univ z)
    (h15 : D.γ^2*frac univ D.W.p r - (D.γ^2)^2 ≤ QGapMasks.signal univ D.W.p F r) :
    ∃ R, D.Match ρ (roundFee ρ D.γ (Δ+2*ρ*D.C)) ((1+ρ)/√D.γ) R := by
  obtain ⟨ha,hb,hl⟩ := D.transfer (s := univ) univ_nonempty
    hρ hr (sq_pos_of_pos hg) hsmall (hδ.trans hΔ) hβ F hF r hrate h9 h15
  exact D.match_of_spectrum hρ (by linarith) hg hδ (by positivity) ha hb hl

#print axioms match_of_spectrum
#print axioms match_of_transfer
end Flagged
end QGapNoise



