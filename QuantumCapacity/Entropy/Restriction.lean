import QuantumCapacity.Entropy.Basic
import QuantumCapacity.Coding.Local

/-! A subset restriction discards the other qubits and supplies fixed
zeroes in their place. This is a channel on the original alphabet. -/
noncomputable section
namespace QuantumCapacity.Entropy
open QIT QGap.Activity Matrix Finset
open scoped Matrix Classical
variable {I : Type} [DecidableEq I] [Fintype I]

def keep (A : Finset I) (x : Basis I) : Basis I := fun i => if i ∈ A then x i else 0
def dropBits (A : Finset I) (x : Basis I) : Basis I := fun i => if i ∈ A then 0 else x i
def partitionBits (A : Finset I) (x : Basis I) := (keep A x, dropBits A x)

omit [Fintype I] in
theorem rejoin (A : Finset I) (x : Basis I) : patch A (keep A x) (dropBits A x) = x := by
  funext i
  by_cases h : i ∈ A <;> simp [patch, keep, dropBits, h]

omit [Fintype I] in
theorem partition_inj (A : Finset I) : Function.Injective (partitionBits A) :=
  Function.LeftInverse.injective (g := fun p : Basis I × Basis I => patch A p.1 p.2) (rejoin A)

def splitIso (A : Finset I) : ReferenceIsometry (Basis I) (Basis I × Basis I) :=
  ReferenceIsometry.ofInjective (partitionBits A) (partition_inj A)

def restrictChannel (A : Finset I) := (splitIso A).outputChannel
def separateChannel (A : Finset I) := Channel.ofReferenceIsometry (splitIso A)

def valid (A : Finset I) (r z : Basis I) : Prop :=
  ∀ i, (i ∈ A → z i = 0) ∧ (i ∉ A → r i = 0)

omit [Fintype I] in
theorem partition_eq (A : Finset I) (r z x : Basis I) :
    (r,z) = partitionBits A x ↔ valid A r z ∧ patch A r z = x := by
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    refine ⟨fun i => ?_, rejoin A x⟩
    by_cases hi : i ∈ A <;> simp [keep, dropBits, hi]
  · rintro ⟨h,rfl⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · by_cases hi : i ∈ A <;> simp [partitionBits, keep, patch, hi, h i]
    · by_cases hi : i ∈ A <;> simp [partitionBits, dropBits, patch, hi, h i]

theorem factor_eq (A : Finset I) (r c z : Basis I) :
    factor A r c z = if valid A r z ∧ valid A c z then 1 else 0 := by
  let ok := fun i => (i ∈ A → z i = 0) ∧ (i ∉ A → r i = 0) ∧ (i ∉ A → c i = 0)
  have he (i : I) : (if i ∈ A then vac (z i) (z i) else vac (r i) (c i)) =
      if ok i then 1 else 0 := by
    by_cases h : i ∈ A <;> simp [vac, ok, h]
  have hall : (∀ i, ok i) ↔ valid A r z ∧ valid A c z := by
    exact ⟨fun h => ⟨fun i => ⟨(h i).1,(h i).2.1⟩,fun i => ⟨(h i).1,(h i).2.2⟩⟩,
      fun h i => ⟨(h.1 i).1,(h.1 i).2,(h.2 i).2⟩⟩
  simp only [factor, he, prod_ite_zero, prod_const_one, mem_univ, forall_const, hall]

theorem split_entry (A : Finset I) (M : CMatrix (Basis I)) (r z c w : Basis I) :
    (separateChannel A).map M (r,z) (c,w) =
      if valid A r z ∧ valid A c w then M (patch A r z) (patch A c w) else 0 := by
  change MatrixMap.ofReferenceIsometry (splitIso A) M (r,z) (c,w) = _
  rw [MatrixMap.ofReferenceIsometry_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [splitIso, ReferenceIsometry.ofInjective, partition_eq]
  by_cases h : valid A r z <;> by_cases h' : valid A c w <;>
    simp [h, h', ite_mul, mul_ite, apply_ite star]

theorem restrict_reset (A : Finset I) (M : QGap.Activity.State I) :
    (restrictChannel A).map (complexify M) = complexify (reset A M) := by
  ext r c
  rw [restrictChannel, ReferenceIsometry.outputChannel_map, ← MatrixMap.ofReferenceIsometry_apply]
  change (∑ z, (separateChannel A).map (complexify M) (r,z) (c,z)) = ((reset A M r c : ℝ) : ℂ)
  simp only [split_entry, reset, Matrix.of_apply, Complex.ofReal_sum, factor_eq]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : valid A r z ∧ valid A c z <;> simp [h,complexify]

theorem separate_unit (A : Finset I) (x y : Basis I) :
    (separateChannel A).map (Matrix.single x y 1) =
      Matrix.single (partitionBits A x) (partitionBits A y) 1 :=
  MatrixMap.ofReferenceIsometry_ofInjective_single _ _ _ _

theorem restrict_unit (A : Finset I) (x y : Basis I) :
    (restrictChannel A).map (Matrix.single x y 1) =
    if dropBits A x = dropBits A y then Matrix.single (keep A x) (keep A y) 1 else 0 := by
  rw [restrictChannel, ReferenceIsometry.outputChannel_map, ← MatrixMap.ofReferenceIsometry_apply]
  change partialTraceB ((separateChannel A).map _) = _
  rw [separate_unit]
  ext i j
  simp only [partialTraceB, partitionBits, Matrix.single_apply, Prod.mk.injEq]
  rw [sum_eq_single (dropBits A x)]
  · by_cases h : dropBits A x = dropBits A y <;> simp [h, Matrix.single_apply, eq_comm]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

end QuantumCapacity.Entropy
end
