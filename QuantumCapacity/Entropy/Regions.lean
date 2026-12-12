import QuantumCapacity.Entropy.Restriction
import QuantumCapacity.Coding.Tensor

/-! Restrict an overlapping pair of sets to disjoint registers. The first
register contains the part outside the conditioning set. Removing sites
from the second register is a local channel independent of the input. -/
noncomputable section
namespace QuantumCapacity.Entropy
open QIT QGap.Activity Matrix Finset
open scoped Matrix Classical
variable {I : Type} [DecidableEq I] [Fintype I] {D K J : Finset I}

omit [Fintype I] in
lemma drop_iff {A : Finset I} {x y : Basis I} :
    dropBits A x = dropBits A y ↔ ∀ i, i ∉ A → x i = y i := by
  constructor
  · intro h i hi
    simpa [dropBits,hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ A <;> simp [dropBits, hi, h]

omit [Fintype I] in
lemma drop_split (hd : Disjoint D K) (x y : Basis I) :
    dropBits K x = dropBits K y ↔
      dropBits (D ∪ K) x = dropBits (D ∪ K) y ∧ keep D x = keep D y := by
  simp only [drop_iff, mem_union, not_or]
  constructor
  · intro h
    refine ⟨fun i hi => h i hi.2, ?_⟩
    funext i
    by_cases hi : i ∈ D
    · have hK : i ∉ K := by exact (Finset.disjoint_left.mp hd hi)
      simp [keep, hi, h i hK]
    · simp [keep, hi]
  · rintro ⟨h,h'⟩ i hi
    by_cases hi' : i ∈ D
    · simpa [keep, hi'] using congrFun h' i
    · exact h i ⟨hi',hi⟩

omit [Fintype I] in
lemma drop_shrink (h : J ⊆ K) (hd : Disjoint D K) (x y : Basis I) :
    dropBits (D ∪ J) x = dropBits (D ∪ J) y ↔
      dropBits (D ∪ K) x = dropBits (D ∪ K) y ∧
        dropBits J (keep K x) = dropBits J (keep K y) := by
  simp only [drop_iff, mem_union, not_or]
  constructor
  · intro g
    refine ⟨fun i hi => g i ⟨hi.1,fun hij => hi.2 (h hij)⟩, ?_⟩
    intro i hi
    by_cases hk : i ∈ K
    · have hn : i ∉ D := fun hi' => disjoint_left.mp hd hi' hk
      simp [keep,hk,g i ⟨hn,hi⟩]
    · simp [keep,hk]
  · rintro ⟨g,g'⟩ i hi
    by_cases hk : i ∈ K
    · simpa [keep,hk] using g' i hi.2
    · exact g i ⟨hi.1,hk⟩

omit [Fintype I] in
lemma keep_subset (h : J ⊆ K) (x : Basis I) : keep J (keep K x) = keep J x := by
  funext i
  by_cases hi : i ∈ J
  · simp [keep, hi, h hi]
  · simp [keep, hi]

def region (D K : Finset I) := (separateChannel D).comp (restrictChannel (D ∪ K))

theorem region_unit (hd : Disjoint D K) (x y : Basis I) :
    (region D K).map (Matrix.single x y 1) =
    if dropBits (D ∪ K) x = dropBits (D ∪ K) y then
      Matrix.single (keep D x,keep K x) (keep D y,keep K y) 1 else 0 := by
  have h (z : Basis I) : partitionBits D (keep (D ∪ K) z) = (keep D z,keep K z) := by
    refine Prod.ext (keep_subset subset_union_left _) (funext fun i => ?_)
    by_cases hi : i ∈ D
    · simp [partitionBits, keep, dropBits, hi, disjoint_left.mp hd hi]
    · simp [partitionBits, keep, dropBits, hi]
  change (separateChannel D).map ((restrictChannel (D ∪ K)).map _) = _
  rw [restrict_unit]
  split
  · rw [separate_unit, h, h]
  · rw [map_zero]

theorem region_marginal (hd : Disjoint D K) (ρ : QIT.State (Basis I)) :
    ((region D K).applyState ρ).marginalB = (restrictChannel K).applyState ρ := by
  have hm : (Channel.traceOutLeft _ _).comp (region D K) = restrictChannel K := by
    apply Coding.channel_ext
    intro x y i j
    change partialTraceA ((region D K).map (Matrix.single x y 1)) i j =
      (restrictChannel K).map (Matrix.single x y 1) i j
    rw [region_unit hd, restrict_unit]
    simp only [drop_split hd x y]
    by_cases ho : dropBits (D ∪ K) x = dropBits (D ∪ K) y
    · rw [ite_eq_left ho]
      simp only [partialTraceA, Matrix.single_apply, Prod.mk.injEq]
      rw [sum_eq_single (keep D x)]
      · by_cases h : keep D x = keep D y <;> simp [ho,h,Matrix.single_apply,eq_comm]
      · intro z _ hz
        simp [Ne.symm hz]
      · simp
    · simp [ho,partialTraceA]
  rw [← hm, Channel.applyState_comp, Channel.traceOutLeft_applyState]

theorem shrink (h : J ⊆ K) (hd : Disjoint D K) (ρ : QIT.State (Basis I)) :
    Coding.right (restrictChannel J) ((region D K).applyState ρ) =
      (region D J).applyState ρ := by
  have hJ := hd.mono_right h
  have hC : ((Channel.idChannel _).prod (restrictChannel J)).comp (region D K) =
      region D J := by
    apply Coding.channel_ext
    intro x y i j
    change ((Channel.idChannel _).prod (restrictChannel J)).map
      ((region D K).map (Matrix.single x y 1)) i j = (region D J).map (Matrix.single x y 1) i j
    rw [region_unit hd, region_unit hJ]
    simp only [drop_shrink h hd x y]
    by_cases ho : dropBits (D ∪ K) x = dropBits (D ∪ K) y
    · rw [ite_eq_left ho, single_prod_eq_kronecker_single, Channel.prod_map_kronecker,
        Channel.idChannel_map_eq_linearMap_id, LinearMap.id_apply, restrict_unit, keep_subset h,
        keep_subset h]
      by_cases he : dropBits J (keep K x) = dropBits J (keep K y)
      · rw [ite_eq_left he, ite_eq_left ⟨ho,he⟩, single_prod_eq_kronecker_single]
      · simp [he,Matrix.kronecker]
    · simp [ho]
  rw [← hC, Channel.applyState_comp]
  rfl

end QuantumCapacity.Entropy
end
