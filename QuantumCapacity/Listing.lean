import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup

/-! An explicit basis order. -/
noncomputable section
namespace QuantumCapacity

structure Listing (A : Type) where
  items : List A
  nodup : items.Nodup
  full : ∀ a : A, a ∈ items

namespace Listing
variable {A : Type}
def ofFintype (A : Type) [Fintype A] : Listing A :=
  ⟨Finset.univ.toList, Finset.nodup_toList _, fun x => by simp⟩

theorem length [Fintype A] (l : Listing A) : l.items.length = Fintype.card A := by
  classical
  have h : l.items.toFinset = Finset.univ := by ext x; simp [l.full]
  rw [← List.toFinset_card_of_nodup l.nodup, h, Finset.card_univ]

def index [Fintype A] [DecidableEq A] (l : Listing A) : A ≃ Fin (Fintype.card A) :=
  Equiv.ofBijective
    (fun a => (⟨l.items.idxOf a, l.length ▸ List.idxOf_lt_length_iff.mpr (l.full a)⟩ :
      Fin (Fintype.card A))) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,(Fintype.card_fin _).symm⟩
    intro x y h
    have he : l.items.idxOf x = l.items.idxOf y := congrArg Fin.val h
    exact (List.idxOf_inj (l.full x)).mp he)

theorem index_val [Fintype A] [DecidableEq A] (l : Listing A) (a : A) :
    (l.index a).val = l.items.idxOf a := rfl

end Listing

end QuantumCapacity
end
