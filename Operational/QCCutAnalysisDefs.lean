import QGapCompilerQ19
import QuantumCapacity.Description

/-!
Finite tests of a strict capacity lower bound. A candidate provides a joint
reference-input vector with signed rational real and imaginary coordinates.
The index map can be any injection, with missing coordinates filled by zero.
The final inequality uses natural logarithms and includes the error of the
series for log 2, also for negative thresholds.
-/
noncomputable section
open Matrix Finset QGapCompiler
namespace QuantumCapacity.QCut

abbrev Witness := ℕ × ℕ × List (Fraction × Fraction)

abbrev Ix (x : ChoiCode) (n : ℕ) := (Fin n → x.In) × (Fin n → x.In)

def decode (z : Fraction × Fraction) : ℂ :=
  (z.1.value : ℂ) + z.2.value * Complex.I

def amplitudes {I : Type} (v : List (Fraction × Fraction)) (idx : I → ℕ) (i : I) : ℂ :=
  decode (v.getD (idx i) ((0,0,0),(0,0,0)))

def mass {I : Type} [Fintype I] (u : I → ℂ) : ℝ :=
  ∑ i, (u i * star (u i)).re

def pureM {I : Type} [Fintype I] (u : I → ℂ) : Square I :=
  Matrix.of fun i j => u i * star (u j) / (mass u : ℂ)

def entropy {I : Type} [Fintype I] [DecidableEq I] (m : ℕ) (M : Square I) : ℝ :=
  ∑ i ∈ range m, (M * (1 - M)^(i+1)).trace.re / ((i:ℝ)+1)

def ln2 (m : ℕ) : ℝ :=
  ∑ i ∈ range m, ((1:ℝ)/2)^(i+1) / ((i:ℝ)+1)

def margin (x : ChoiCode) (r : Fraction) (n m : ℕ) : ℝ :=
  (n:ℝ) * r.value * ln2 m +
    ((((x.1+1)^n * (x.2.1+1)^n : ℕ):ℝ) + (n:ℝ) * (r.1 + r.2.1 : ℕ) * 2) / ((m:ℝ)+1)

def score (x : ChoiCode) (n m : ℕ) (u : Ix x n → ℂ) : ℝ :=
  let W := act (stack (fun _ : Fin n => x.matrix)) (pureM u)
  entropy m (discard W) - entropy m W

def Accepts (x : ChoiCode) (r : Fraction) (c : Witness) (idx : Ix x c.1 → ℕ) : Prop :=
  let u := amplitudes c.2.2 idx
  0 < c.1 ∧ 0 < c.2.1 ∧ 0 < mass u ∧ margin x r c.1 c.2.1 < score x c.1 c.2.1 u

end QuantumCapacity.QCut
end
