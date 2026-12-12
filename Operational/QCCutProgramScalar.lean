import QCCutAnalysisDefs
import QGapOperationalTable
import QuantumCapacity.Computability.Expressions

/-! Exact scalar expressions used in the polynomial lower-cut certificate.
Only the final comparisons need a sign test. -/
noncomputable section
namespace QuantumCapacity.Effective
open ScalarCode

variable {ι A : Type} [Primcodable A] {s : ι → A}
  {U : ι → Type} [∀ i, Numbering (U i)] [∀ i, Catalogue (U i)] [∀ i, Fintype (U i)]
  {k : ι → ℕ}

theorem CExpr.realPart {x : ι → ℂ} (h : CExpr s x) : RExpr s (fun i => (x i).re) :=
  ((h.add h.star).div RExpr.two.complex).congr fun i => by
    rw [Complex.re_eq_add_conj, Complex.ofReal_ofNat]
    rfl

namespace RExpr
variable {x y : ι → ℝ}

theorem fractionValue {r : ι → Fraction} (h : Track s r) : RExpr s (fun i => (r i).value) :=
  ⟨_, h.map QGapTable.realCode_primrec, fun _ => QGapTable.realCode_value _⟩

theorem finiteSum {f : ∀ i, U i → ℝ} (e : Enum s U)
    (h : RExpr (extend s U) (fun z => f z.1 z.2)) : RExpr s (fun i => ∑ a, f i a) :=
  (CExpr.sum (f := fun i a => (f i a : ℂ)) e h.complex).congr
    (fun _ => (Complex.ofReal_sum ..).symm)

theorem sumRange {f : ι → ℕ → ℝ} (hk : Track s k)
    (h : RExpr (extend s (fun i => Fin (k i))) (fun z => f z.1 z.2.val)) :
    RExpr s (fun i => ∑ a ∈ Finset.range (k i), f i a) :=
  (finiteSum (f := fun i a => f i a.val) (Enum.fin hk) h).congr
    (fun i => Fin.sum_univ_eq_sum_range (f i) (k i))

theorem strictLt (h : RExpr s x) (g : RExpr s y)
    (hs : PrimrecPred (fun a : ScalarCode => 0 ≤ (value a).re)) :
    Decides s (fun i => x i < y i) := by
  classical
  obtain ⟨c,hc,e⟩ := (h.sub g).complex
  exact (hc.predicate hs).not.congr fun i => by
    rw [e, Complex.ofReal_re, not_le, sub_neg]

end RExpr
end QuantumCapacity.Effective
end
