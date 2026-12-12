import QuantumCapacity.Channels
import QuantumCapacity.Computability.Scalar

/-! Exact input and output conventions for the uniform approximation problem.
The classical input is a string of integers. Proofs of positivity, trace
preservation and the value of the capacity are never passed to a program. -/
noncomputable section

namespace QuantumCapacity

/-- Dimensions minus one, then the unnormalized Choi matrix in row-major
order. The output index varies fastest in each copy of the tensor product. -/
abbrev ChoiCode := ℕ × ℕ × List ScalarCode

namespace ChoiCode

abbrev In (x : ChoiCode) := Fin (x.1 + 1)
abbrev Out (x : ChoiCode) := Fin (x.2.1 + 1)
abbrev System (x : ChoiCode) := QIT.Channel x.In x.Out

def index (x : ChoiCode) (i j : x.In × x.Out) : ℕ :=
  ((i.1.val * (x.2.1 + 1) + i.2.val) * (x.1 + 1) + j.1.val) * (x.2.1 + 1) + j.2.val

def matrix (x : ChoiCode) : QIT.CMatrix (x.In × x.Out) :=
  Matrix.of fun i j => ScalarCode.value (x.2.2.getD (x.index i j) 0)

/-- No default channel on malformed inputs. -/
def Presents (x : ChoiCode) (N : x.System) : Prop :=
  x.2.2.length = ((x.1 + 1) * (x.2.1 + 1)) ^ 2 ∧ N.map.choi = x.matrix

theorem Presents.algebraic {x : ChoiCode} {N : x.System} (h : x.Presents N)
    (i j : x.In × x.Out) : IsAlgebraic ℚ (N.map.choi i j) := by
  rw [h.2]
  exact ScalarCode.algebraic _

theorem Presents.unique {x : ChoiCode} {N M : x.System}
    (hN : x.Presents N) (hM : x.Presents M) : N = M := by
  have h : N.map = M.map := by
    rw [← QIT.MatrixMap.ofChoiMatrix_choi N.map, ← QIT.MatrixMap.ofChoiMatrix_choi M.map,
      hN.2, hM.2]
  cases N
  cases M
  cases h
  rfl

end ChoiCode

/-- Signed rational output. No rounding to a prescribed grid is required. -/
abbrev Fraction := ℕ × ℕ × ℕ

namespace Fraction

def value (r : Fraction) : ℝ := ((r.1 : ℝ) - r.2.1) / (r.2.2 + 1 : ℝ)

def compareLE (r s : Fraction) : Bool :=
  decide (r.1 * (s.2.2 + 1) + s.2.1 * (r.2.2 + 1) ≤
          s.1 * (r.2.2 + 1) + r.2.1 * (s.2.2 + 1))

theorem compareLE_iff (r s : Fraction) : compareLE r s = true ↔ r.value ≤ s.value := by
  unfold compareLE value
  rw [decide_eq_true_iff, div_le_div_iff₀ (by positivity) (by positivity), sub_mul, sub_mul,
    sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  norm_cast

theorem computable_compareLE : Computable₂ compareLE := by
  open Primrec in
  exact ((nat_le.decide.comp
    (nat_add.comp (nat_mul.comp (fst.comp fst) (succ.comp (snd.comp (snd.comp snd))))
      (nat_mul.comp (fst.comp (snd.comp snd)) (succ.comp (snd.comp (snd.comp fst)))))
    (nat_add.comp (nat_mul.comp (fst.comp snd) (succ.comp (snd.comp (snd.comp fst))))
      (nat_mul.comp (fst.comp (snd.comp fst)) (succ.comp (snd.comp (snd.comp snd)))))).to₂).to_comp

end Fraction

def tolerance (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by unfold tolerance; positivity

/-- A single ordinary Turing program. It is required to halt at each precision
on all valid descriptions, with no termination requirement on other strings. -/
def UniformApproximation : Prop :=
  ∃ f : ChoiCode × ℕ →. Fraction, Partrec f ∧
    ∀ (x : ChoiCode) (N : x.System), x.Presents N → ∀ k : ℕ,
      ∃ r ∈ f (x, k), |r.value - N.quantumCapacity| ≤ tolerance k

end QuantumCapacity
end
