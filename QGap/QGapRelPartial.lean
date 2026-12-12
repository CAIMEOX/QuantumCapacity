import QGapRelDefs

/-!
# Partial traces for the labelled strong subadditivity inequality

The large state is indexed by L × K × F, with products associated to
the right. Discarding F produces a state on L × K.
-/
noncomputable section
open Matrix Finset
namespace QGapRel

def trL {L Z : Type*} [Fintype L]
    (M : Matrix (L × Z) (L × Z) ℂ) : Matrix Z Z ℂ :=
  Matrix.of fun i j => ∑ l, M (l,i) (l,j)

def trF {L K F : Type*} [Fintype F]
    (M : Matrix (L × K × F) (L × K × F) ℂ) : Matrix (L × K) (L × K) ℂ :=
  Matrix.of fun i j => ∑ f, M (i.1,i.2,f) (j.1,j.2,f)

def dropMean {W L K F : Type*} [Fintype W] [Fintype F]
    (w : W → ℝ) (A : W → Matrix (L × K × F) (L × K × F) ℂ) :=
  ∑ i, (w i : ℂ) • trF (A i)

end QGapRel

#print axioms QGapRel.trL
#print axioms QGapRel.dropMean
