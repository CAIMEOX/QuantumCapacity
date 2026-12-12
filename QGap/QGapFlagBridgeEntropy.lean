import QGapFlagBridgeCells

/-!
# The same conditional entropy before and after the extra readouts

Condition on F to read the initial deficit from X_U. Condition on
(F,S,T) to match the full public record with the partitions used by
the fourth moment and rounding arguments.
-/
open Finset Real QGap.Resampling QGap.Readback QGap.Readback.Tags
open scoped Classical
noncomputable section
namespace QGap.FlagBridge.Experiment
variable {ι Ω : Type} [Fintype Ω] [LinearOrder ι] [Fintype ι] (e : Experiment ι Ω)

def initialMix : Mixture (Point ι Ω) (Flags ι) (Body ι Ω) where
  P := e.jointLaw
  W := e.W
  branch f := (e.D.branch f).P
  idx := Prod.snd
  pt := body
  split g := by
    rw [e.disintegrate]
    apply e.W.E_congr
    intro f _
    exact QGapNoise.Flagged.mixed_fixed e.ρ_lo (univ : Finset ι) ((e.D.branch f).P.E (g f))

def outerW : QGapNoise.Law (Outer ι) where
  p q := e.W.p q.1 * (e.μST.mass q.2.1 * e.μST.mass q.2.2)
  nn q := mul_nonneg (e.W.nn _) (mul_nonneg (e.μST.nonneg _) (e.μST.nonneg _))
  total := by
    simp only [Fintype.sum_prod_type, ← mul_sum, e.μST.total, mul_one, e.W.total]

lemma outer_E (g : Outer ι → ℝ) :
    e.outerW.E g = e.W.E (fun f => QGapMasks.joint univ e.ρ (fun a b => g (f,a,b))) := by
  have hu : (univ : Finset ι).powerset = univ := by ext; simp
  simp only [QGapNoise.Law.E, QGapNoise.Law.raw, outerW, Fintype.sum_prod_type,
    QGapMasks.joint,QGapMasks.mixed,hu,mul_sum,mul_assoc]
  rfl

def fullMix : Mixture (Point ι Ω) (Outer ι) (Body ι Ω) where
  P := e.jointLaw
  W := e.outerW
  branch q := (e.D.branch q.1).P
  idx := key
  pt := body
  split g := by
    rw [e.disintegrate,e.outer_E]
    rfl

lemma first_eq (s t : Point ι Ω) :
    e.first t = e.first s ↔ t.2 = s.2 ∧ (body t).1 ∈ e.initial.cell (body s).1 := by
  obtain ⟨⟨w,⟨a,b,c⟩,n⟩,f⟩ := s
  obtain ⟨⟨w',⟨a',b',c'⟩,n'⟩,f'⟩ := t
  change (_, (⟨a',fun i => e.X w' i⟩ : Σ a : Finset ι, ↥a → Bool)) =
    (_, (⟨a, fun i => e.X w i⟩ : Σ a : Finset ι, ↥a → Bool)) ↔
    f' = f ∧ (w',a') ∈ e.initial.cell (w,a)
  simp only [Prod.mk.injEq,initial,mem_filter,mem_univ,true_and]
  by_cases h : a' = a
  · subst a'
    simp [funext_iff]
  · simp [h]

lemma first_fits : e.initialMix.Fits e.first (fun f => (e.D.branch f).Z ∅ ∅) := by
  intro s t
  rw [e.first_eq]
  change _ ↔ t.2 = s.2 ∧ body t ∈ ((e.D.branch s.2).Z ∅ ∅).cell (body s)
  simp [QGapNoise.Model.Z,D]

lemma add_X (s t : Point ι Ω) (a b : Finset ι) :
    body t ∈ ((e.D.branch s.2).Z univ b).cell (body s) ↔
      body t ∈ ((e.D.branch s.2).Z a b).cell (body s) ∧ e.x t.1 = e.x s.1 := by
  simp only [QGapNoise.Model.Z,mem_filter,mem_univ,true_and,true_implies]
  change (_ ∧ (∀ i, e.x t.1 i = e.x s.1 i) ∧ _) ↔
    (_ ∧ (∀ i ∈ a, e.x t.1 i = e.x s.1 i) ∧ _) ∧ _
  rw [funext_iff]
  exact ⟨fun h => ⟨⟨h.1, fun i _ => h.2.1 i,h.2.2⟩,h.2.1⟩,
    fun h => ⟨h.1.1,h.2,h.1.2.2⟩⟩

lemma first_augmented :
    e.initialMix.Fits (fun s => (e.first s,e.x s.1))
      (fun f => (e.D.branch f).Z univ ∅) := by
  intro s t
  rw [Prod.mk.injEq, e.first_fits s t]
  change (t.2 = s.2 ∧ body t ∈ ((e.D.branch s.2).Z ∅ ∅).cell (body s)) ∧ _ ↔
    t.2 = s.2 ∧ body t ∈ ((e.D.branch s.2).Z univ ∅).cell (body s)
  rw [e.add_X s t ∅ ∅, and_assoc]

lemma first_identity : condH e.jointLaw e.first (fun s => e.x s.1) =
    e.W.E (fun f => (e.D.branch f).P.H ((e.D.branch f).Z univ ∅) -
      (e.D.branch f).P.H ((e.D.branch f).Z ∅ ∅)) :=
  e.initialMix.entropy e.first_fits e.first_augmented

lemma delta_identity [Nonempty ι] :
    (1 - e.D.δ univ) * Fintype.card ι = condH e.jointLaw e.first (fun s => e.x s.1) := by
  have hn := (QGapFourth.Data.card_pos_real ι).ne'
  rw [e.first_identity, mul_comm, mul_sub, mul_one,
    QGapNoise.Flagged.δ, ← QGapNoise.Law.E_mul]
  simp only [QGapNoise.Model.G, card_empty, Nat.cast_zero,add_zero,card_univ,
    mul_div_cancel₀ _ hn,QGapNoise.Law.E_sub,QGapNoise.Law.E_const]
  ring_nf
  rfl

lemma delta_bound [Nonempty ι] {δ : ℝ}
    (hx : (1-δ)*Fintype.card ι ≤ e.entropyF e.X - 2*e.τ*Fintype.card ι) :
    e.D.δ univ ≤ δ := by
  have h := hx.trans e.first_entropy
  rw [← e.delta_identity] at h
  exact sub_le_sub_iff_left _ |>.mp (le_of_mul_le_mul_right h (QGapFourth.Data.card_pos_real ι))

lemma full_fits :
    e.fullMix.Fits e.Z (fun q => (e.D.branch q.1).Z q.2.1 q.2.2) := by
  intro s t
  obtain ⟨⟨w,⟨a,b,c⟩,n⟩,f⟩ := s
  obtain ⟨⟨w',⟨a',b',c'⟩,n'⟩,f'⟩ := t
  change _ ↔ (f',b',c') = (f,b,c) ∧ ((w',a'),n') ∈
    ((e.D.branch f).Z b c).cell ((w,a),n)
  have ha : a' = a ∧ b' = b ∧ c' = c ∨ (a',b',c') ≠ (a,b,c) := by
    by_cases h : (a',b',c') = (a,b,c)
    · left; simpa using h
    exact Or.inr h
  rcases ha with ⟨rfl,rfl,rfl⟩ | h
  · simp [Z,extra,record,side,masks,x,noisy,QGapNoise.Model.Z,
      QGapNoise.Model.x,QGapNoise.Model.v,QGapNoise.Model.y,D,initial,funext_iff,
      and_assoc,and_left_comm,and_comm]
    intro _ _
    simp [U,S,T,and_left_comm,and_comm]
  · have hn : e.Z ((w',(a',b',c'),n'),f') ≠ e.Z ((w,(a,b,c),n),f) :=
      fun he => h (congrArg (fun q : Extra ι × Flags ι => q.1.1) he)
    rw [iff_of_false hn]
    rintro ⟨h',hm⟩
    obtain ⟨_,hb,hc⟩ := Prod.mk.injEq .. |>.mp h' |>.imp_right (Prod.mk.injEq .. |>.mp)
    simp only [QGapNoise.Model.Z,D,initial,mem_filter,mem_univ,true_and] at hm
    have hu : a' = a := hm.1.1
    exact h (by rw [hu,hb,hc])

lemma full_augmented :
    e.fullMix.Fits (fun s => (e.Z s,e.x s.1))
      (fun q => (e.D.branch q.1).Z univ q.2.2) := by
  intro s t
  rw [Prod.mk.injEq, e.full_fits s t]
  change (key t = key s ∧ body t ∈
    ((e.D.branch s.2).Z (key s).2.1 (key s).2.2).cell (body s)) ∧ _ ↔
    key t = key s ∧ body t ∈ ((e.D.branch s.2).Z univ (key s).2.2).cell (body s)
  rw [e.add_X s t (key s).2.1 (key s).2.2, and_assoc]

theorem remaining_identity :
    condH e.jointLaw e.Z (fun s => e.x s.1) = e.D.remaining e.ρ := by
  have h := e.fullMix.entropy e.full_fits e.full_augmented
  exact h.trans (e.outer_E _)

theorem entropy_X [Nonempty ι] {δ : ℝ}
    (hx : (1-δ)*Fintype.card ι ≤ e.entropyF e.X - 2*e.τ*Fintype.card ι) :
    (1 - (δ + 2*e.ρ + 2*e.ρ*e.D.C)) * Fintype.card ι ≤
      condH e.jointLaw e.Z (fun s => e.x s.1) := by
  rw [e.remaining_identity]
  exact e.D.remaining_lower e.draw (e.delta_bound hx)

#print axioms delta_bound
#print axioms remaining_identity
#print axioms entropy_X
end QGap.FlagBridge.Experiment
