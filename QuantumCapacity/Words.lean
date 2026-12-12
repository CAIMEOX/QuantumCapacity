import MIPRE.SubgroupTestValue
import QGapReadback

/-! Transport MIPRE's finite actions to the project's Q12 readback convention. -/
namespace QuantumCapacity.Words

open SubgroupTestValue
open QGap.Readback (walk step actual bit)

/-- MIPRE uses true for inverse and treats an unknown generator as identity.
QGap uses true for forward. Composition acts from the right in both files. -/
def normalize (s : ℕ) : SubgroupTestValue.Word → QGap.Readback.Word (Fin s)
  | [] => []
  | (i, inv) :: w =>
    if h : i < s then (⟨i, h⟩, !inv) :: normalize s w else normalize s w

variable {s : ℕ} (a : FiniteAction s)

theorem walk_normalize (w : SubgroupTestValue.Word) :
    walk a.σ (normalize s w) = a.wordPerm w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rcases l with ⟨i, inv⟩
    have e : a.wordPerm ((i, inv) :: w) = a.letterPerm (i, inv) * a.wordPerm w := by
      simp only [FiniteAction.wordPerm, List.map_cons, List.prod_cons]
    rw [e]
    by_cases h : i < s
    · cases inv <;> ext x <;>
        simp [normalize, h, walk, ih, step, FiniteAction.letterPerm, Equiv.Perm.mul_apply]
    · simp [normalize, h, ih, FiniteAction.letterPerm]

theorem actual_stabilizer {I : Type} (words : I → SubgroupTestValue.Word)
    (x : Fin a.N) (i : I) :
    actual (fun j => normalize s (words j)) a.σ x i =
      decide (a.InStab x (words i)) := by
  unfold actual bit FiniteAction.InStab
  simp only [walk_normalize]

/-- Even an out-of-bounds literal must be false. One and the same action is
used for every word and every clause. -/
theorem passes_iff_readback (K : List SubgroupTestValue.Word)
    (clauses : List (List (ℕ × Bool))) (x : Fin a.N) :
    a.Passes K clauses x ↔
      ∃ c ∈ clauses, ∀ lit ∈ c, ∃ h : lit.1 < K.length,
        actual (fun i : Fin K.length => normalize s (K.get i)) a.σ x ⟨lit.1, h⟩ = lit.2 := by
  simp only [FiniteAction.Passes, FiniteAction.LitHolds, actual, bit, walk_normalize,
    FiniteAction.InStab, List.get_eq_getElem]

end QuantumCapacity.Words
