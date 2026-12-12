import QGapNoiseSecant
import QGapFourth

/-!
# Common record for Q8.3 and Q9

The matching rule reads the flag, the initial observation cell, both masks,
and exactly the symbols selected by them. It cannot see the test mask J.
-/
open Finset QGapFourth
noncomputable section

namespace QGapNoise.Flagged

variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι] [Fintype α]
  (D : Flagged ι α Ω)

def data (f : α) (S T J : Finset ι) (w : Model.Space ι Ω) : Data ι (α × Finset Ω) where
  F := (f, (D.branch f).initial.cell w.1)
  X := fun i => val ((D.branch f).x i) w
  Y := fun i => val ((D.branch f).y i) w
  V₀ := fun i => val ((D.branch f).v i) w
  S := S
  T := T
  J := J
  xSign i := by unfold val spin; split <;> norm_num
  ySign i := by unfold val spin; split <;> norm_num

structure Match (ρ δ₀ K : ℝ) (R : Rule ι (α × Finset Ω)) : Prop where
  valid : ∀ f S T w, (D.data f S T ∅ w).Valid R K
  penalty : D.W.E (fun f => QGapMasks.joint univ ρ (fun S T =>
    (D.branch f).P.E (fun w => (D.data f S T ∅ w).penalty R))) ≤ δ₀

end QGapNoise.Flagged

#print axioms QGapNoise.Flagged.data
#print axioms QGapNoise.Flagged.Match
