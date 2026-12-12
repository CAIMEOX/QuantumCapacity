import QGapActivityMask
import QGapActivityState

/-!
# Physical weak signals, (4) to (9)

The whole mixture at fixed public flags is shared by all subsystem entropy
queries. The same independent U mask is used for every target row. The
only external entropy assumptions are listed in Activity.Principles.
-/
open Finset Real QGapMasks QGapNoise QGapSignals QGap.Activity
open QGap.Resampling (Flags)
noncomputable section

namespace QGap.FlagBridge.Experiment
variable {ι Ω : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω]

/-- Both species of signals use the same index set. Sum tags distinguish
X and V sites even when both are sent at the same position. -/
def sites (A J : Finset ι) : Finset (ι ⊕ ι) :=
  A.image Sum.inl ∪ J.image Sum.inr

omit [Fintype ι] in
@[simp] lemma left_site (A J : Finset ι) (i : ι) : Sum.inl i ∈ sites A J ↔ i ∈ A := by
  simp [sites]

omit [Fintype ι] in
@[simp] lemma right_site (A J : Finset ι) (j : ι) : Sum.inr j ∈ sites A J ↔ j ∈ J := by
  simp [sites]

omit [Fintype ι] in
lemma insert_X (A J : Finset ι) (i : ι) :
    sites (insert i A) J = insert (Sum.inl i) (sites A J) := by
  ext (j|j) <;> simp

omit [Fintype ι] in
lemma sites_union (A J K : Finset ι) :
    sites A J ∪ sites A K = sites A (J ∪ K) := by
  ext (j|j) <;> simp

omit [Fintype ι] in
lemma sites_inter (A J K : Finset ι) :
    sites A J ∩ sites A K = sites A (J ∩ K) := by
  ext (j|j) <;> simp

/-- The rate proof works for arbitrary positive τ ≤ 1/2, in particular
τ = t². The proof of the bounds does not require a relation between t and u. -/
structure Probe (e : Experiment ι Ω) where
  H : Principles (ι ⊕ ι)
  t : ℝ
  u : ℝ
  β : ℝ
  ht : 0 < t
  ht' : t ≤ 1/2
  hu : 0 < u
  hu' : u < 1/2
  hb : β ∈ Set.Icc 0 1
  hτ : 0 < e.τ

namespace Probe
variable {e : Experiment ι Ω} (q : Probe e)

def θ : ι ⊕ ι → ℝ := Sum.elim (fun _ => q.t) (fun _ => q.u)
def symbols (f : Flags ι) : ι ⊕ ι → Model.Space ι Ω → Bool :=
  Sum.elim (e.plain f).x (e.plain f).v

def total (f : Flags ι) := ensemble (e.plain f).P q.θ (symbols (e := e) f)
def Hsub (f : Flags ι) (A J : Finset ι) :=
  q.H.entropy (reset (sites A J) (q.total f))

/-- Physical entropy deficit for fixed activity and survival sets. -/
def deficit (f : Flags ι) (A J : Finset ι) :=
  (A.card : ℝ) * bitH q.t + J.card * bitH q.u - q.Hsub f A J

def factorX (f : Flags ι) (i : ι) := 1 + q.β * weightOf f i
def activation (f : Flags ι) (i : ι) := e.τ * q.factorX f i

def Df (f : Flags ι) (J : Finset ι) :=
  ev univ (q.activation f) (fun A => q.deficit f A J)

def DY (f : Flags ι) := q.deficit f ∅ univ

/-- (4), before and after division by N. -/
def L (f : Flags ι) (J : Finset ι) := (q.Df f J - q.DY f) / (e.τ * bitH q.t)
def F (f : Flags ι) (J : Finset ι) := q.L f J / Fintype.card ι

lemma θ_range (i : ι ⊕ ι) : q.θ i ∈ Set.Icc (0:ℝ) 1 := by
  cases i
  · exact ⟨q.ht.le,by change q.t ≤ 1; linarith [q.ht']⟩
  exact ⟨q.hu.le,by change q.u ≤ 1; linarith [q.hu']⟩

lemma bit_pos : 0 < bitH q.t :=
  div_pos (binEntropy_pos q.ht (by linarith [q.ht'])) (by positivity)

lemma activation_range (f : Flags ι) (i : ι) :
    q.activation f i ∈ Set.Icc (0:ℝ) (2*e.τ) := by
  have h := weight_bounds f i
  have hh := mul_nonneg q.hb.1 h.1
  have he := (mul_le_of_le_one_left h.1 q.hb.2).trans h.2
  rw [activation,factorX,mul_comm 2]
  exact ⟨mul_nonneg q.hτ.le (by linarith),mul_le_mul_of_nonneg_left (by linarith) q.hτ.le⟩

lemma valid (f : Flags ι) : Valid (q.activation f) :=
  fun i => ⟨(q.activation_range f i).1,(q.activation_range f i).2.trans e.τ_hi⟩

/-- One application of SSA to the common state, including coordinates
with zero activity. -/
lemma submod (f : Flags ι) (A J K : Finset ι) :
    q.Hsub f A (J ∪ K) + q.Hsub f A (J ∩ K) ≤ q.Hsub f A J + q.Hsub f A K := by
  have h := q.H.ssa (e.plain f).P q.θ (symbols (e := e) f) q.θ_range (sites A J) (sites A K)
  rw [sites_union,sites_inter] at h
  exact h

lemma deficit_supermod (f : Flags ι) (A : Finset ι) : Supermod (q.deficit f A) := by
  intro J K
  have he : ((J ∩ K).card : ℝ) + (J ∪ K).card = J.card + (K.card:ℝ) := by
    exact_mod_cast card_inter_add_card_union J K
  unfold deficit
  linarith only [q.submod f A J K,congrArg (· * bitH q.u) he]

theorem supermod (f : Flags ι) : Supermod (q.F f) := by
  intro J K
  unfold F L
  rw [← add_div,← add_div,← add_div,← add_div]
  refine div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (mul_pos q.hτ q.bit_pos).le) (by positivity)
  have h : q.Df f J + q.Df f K ≤ q.Df f (J ∪ K) + q.Df f (J ∩ K) := by
    rw [Df,Df,Df,Df,← Masks.ev_add,← Masks.ev_add]
    exact Masks.ev_le (q.valid f) fun A _ => q.deficit_supermod f A J K
  linarith only [h]


lemma blank_entropy (f : Flags ι) : q.Hsub f ∅ ∅ = 0 := by
  rw [Hsub,total,show sites (∅ : Finset ι) ∅ = ∅ by simp [sites],
    reset_empty _ _ _ q.θ_range,q.H.vacuum]

lemma one_column (f : Flags ι) (j : ι) : q.Hsub f ∅ {j} ≤ bitH q.u := by
  rw [Hsub,total,show sites (∅ : Finset ι) {j} = {Sum.inr j} by simp [sites]]
  exact q.H.site _ _ _ q.θ_range (Sum.inr j) q.hu q.hu'

/-- The V-only deficit cannot fall when another column is provided.
This justifies the subtraction of the full V deficit in (4). -/
lemma column_insert (f : Flags ι) (J : Finset ι) (j : ι) :
    q.deficit f ∅ J ≤ q.deficit f ∅ (insert j J) := by
  by_cases hj : j ∈ J
  · rw [insert_eq_of_mem hj]
  have h := q.submod f ∅ {j} J
  rw [show {j} ∪ J = insert j J by ext; simp,show {j} ∩ J = ∅ by ext; simp; grind,
    q.blank_entropy] at h
  rw [deficit,deficit,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
  linarith only [h,q.one_column f j]

lemma column_full (f : Flags ι) (J : Finset ι) : q.deficit f ∅ J ≤ q.DY f := by
  have grow (K : Finset ι) : q.deficit f ∅ J ≤ q.deficit f ∅ (K ∪ J) := by
    induction K using Finset.induction_on with
    | empty => simp
    | @insert j K _ ih =>
      rw [insert_union]
      exact ih.trans (q.column_insert f (K ∪ J) j)
  simpa only [union_eq_left.mpr (subset_univ J),DY] using grow univ

/-- The actual side kets are determined by the raw symbols read in the
partition. Neither the test mask J nor an unmeasured bit is extra data. -/
lemma known (f : Flags ι) (A J : Finset ι) (w u : Model.Space ι Ω)
    (h : u ∈ ((e.plain f).Z A J).cell w) (j : ι ⊕ ι) (hj : j ∈ sites A J) :
    symbols (e := e) f j u = symbols (e := e) f j w := by
  classical
  obtain ⟨_,_,hx,hv⟩ := mem_filter.mp h
  cases j with
  | inl i => exact hx i ((left_site A J i).mp hj)
  | inr i => exact hv i ((right_site A J i).mp hj)

lemma add_row (f : Flags ι) (A J : Finset ι) {i : ι} (hi : i ∉ A) :
    q.deficit f (insert i A) J - q.deficit f A J ≤
      bitH q.t * e.power f i J A := by
  have h := q.H.response (e.plain f).P q.θ (symbols (e := e) f) q.θ_range (sites A J)
    (Sum.inl i) ((e.plain f).Z A J) (by simp [hi]) q.ht q.ht' (known (e := e) f A J)
  rw [← insert_X] at h
  change bitH q.t - (q.Hsub f (insert i A) J - q.Hsub f A J) ≤ bitH q.t * e.power f i J A at h
  rw [deficit,deficit,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  linarith only [h]

lemma deterministic (f : Flags ι) (A J : Finset ι) :
    q.deficit f A J ≤ q.DY f + bitH q.t * ∑ i ∈ A, e.power f i J (A.erase i) := by
  induction A using Finset.induction_on with
  | empty => simpa using q.column_full f J
  | @insert i A hi ih =>
    have h : ∑ j ∈ A, e.power f j J (A.erase j) ≤
        ∑ j ∈ A, e.power f j J ((insert i A).erase j) := by
      refine sum_le_sum fun j _ => e.power_mono f j J ?_
      exact erase_subset_erase _ (subset_insert ..)
    rw [sum_insert hi,erase_insert hi]
    linarith only [ih,q.add_row f A J hi,mul_le_mul_of_nonneg_left h q.bit_pos.le]


/-- (9) for any fixed flag and any fixed extra mask J. The function
averaged on the right is the actual conditional predictor in e.D. -/
theorem fixed_mask (f : Flags ι) (J : Finset ι) :
    q.F f J ≤ ∑ i, q.factorX f i * (e.D.branch f).H univ i ∅ J := by
  have ha := Masks.ev_le (s := univ) (q.valid f) (fun A _ => q.deterministic f A J)
  rw [Masks.ev_add,ev_const,Masks.ev_scale] at ha
  have hb := common_mask univ (q.valid f)
    (show Valid (fun _ : ι => 2*e.τ) from fun _ => ⟨by linarith [e.τ_lo],e.τ_hi⟩)
    (fun i => (q.activation_range f i).2)
    (fun i => e.power f i J) (fun i => e.power_mono f i J)
  have hc : q.Df f J - q.DY f ≤
      bitH q.t * ∑ i, q.activation f i * ev univ (fun _ => 2*e.τ) (e.power f i J) :=
    (sub_le_iff_le_add'.mpr ha).trans (mul_le_mul_of_nonneg_left hb q.bit_pos.le)
  simp_rw [e.power_U,← mul_div_assoc]
  rw [F,L,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (mul_pos q.hτ q.bit_pos)]
  apply hc.trans
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun i _ => le_of_eq (by unfold activation; ring)

/-- No restriction on the extra mask rates beyond conditional Bernoulli
sampling given f. This is the precise input of the fourth moment bridge. -/
theorem h9 (z : Flags ι → ι → ℝ) (hz : ∀ f, Valid (z f)) :
    QGapMasks.signal univ e.D.W.p q.F z ≤
      e.D.weighted univ (fun f i => 1 + q.β * weightOf f i) z := by
  exact sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (Masks.ev_le (hz f) fun J _ => q.fixed_mask f J)
      (e.D.W.nn f)

#print axioms supermod
#print axioms fixed_mask
#print axioms h9

end Probe
end QGap.FlagBridge.Experiment
