import QuantumCapacity.Compiler.Cell

/-! Reindexing the arbitrary joint purification, and the two n-use
output bases. These bijections only change the order of tensor factors. -/
noncomputable section
namespace QuantumCapacity.Compiler
open QIT QGapCompiler QGapCollision
open scoped Matrix ComplexOrder

abbrev Tags (n : ℕ) (X O : Type) (d : ℕ) := Tables (Fin n) X d × (Fin n → O)

def tagIndex (n : ℕ) (X O : Type) (d : ℕ) :
    Tags n X O d ≃ (Fin n → Flags X O d) :=
  (Equiv.prodCongr (tablesEquiv (Fin n) X d) (Equiv.refl _)).trans (packHK _ _ _)

def bodyIndex (n : ℕ) (B A Y : Type) (d : ℕ) :
    BobSide (Fin n) B A Y d ≃ (Fin n → Body (B × A) Y d) where
  toFun b i := (((b.1.1.1 i,b.1.1.2 i), b.1.2 i), b.2 i)
  invFun u := (((fun i => (u i).1.1.1, fun i => (u i).1.1.2), fun i => (u i).1.2),
    fun i => (u i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def eveColumn (n : ℕ) (B A Y P : Type) (d : ℕ) :
    BobSide (Fin n) B A Y d × P ≃
      (Fin n → Y) × (Tagged (Fin n) B A × (Fin n → ZMod d)) × P where
  toFun p := (p.1.2,p.1.1,p.2)
  invFun q := ((q.2.1,q.1),q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def inIndex (n : ℕ) (X K : Type) (d : ℕ) :
    (Fin n → K) × (Fin n → X) × (Fin n → ZMod d) ≃ TensorPower (Letter X K d) n where
  toFun p := word _ n fun i => (p.2.1 i,p.2.2 i,p.1 i)
  invFun x := (fun i => (tensorPowerEquiv n x i).2.2, fun i => (tensorPowerEquiv n x i).1,
    fun i => (tensorPowerEquiv n x i).2.1)
  left_inv p := by simp [word]
  right_inv x := (tensorPowerEquiv n).symm_apply_apply x

variable {X K P : Type} {n d : ℕ}
def inputMat (F : Input (Fin n) X K P d) : Matrix (TensorPower (Letter X K d) n) P ℂ :=
  Matrix.of fun x p =>
    let y := (inIndex n X K d).symm x
    F y.2.1 y.2.2 (y.1,p)

theorem inputMat_apply (F : Input (Fin n) X K P d) (k : Fin n → K)
    (x : Fin n → X) (z : Fin n → ZMod d) (p : P) :
    inputMat F (inIndex n X K d (k,x,z)) p = F x z (k,p) := by simp [inputMat]

def unpack (M : Matrix (TensorPower (Letter X K d) n) P ℂ) : Input (Fin n) X K P d :=
  fun x => Matrix.of fun i j => M (inIndex n X K d (j.1,x,i)) j.2

theorem input_unpack (M : Matrix (TensorPower (Letter X K d) n) P ℂ) :
    inputMat (unpack M) = M := by
  ext x p
  simp [inputMat,unpack]

variable [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] [Fintype P] [NeZero d]

omit [DecidableEq X] [DecidableEq K] in
theorem input_norm (F : Input (Fin n) X K P d) :
    hs (inputMat F) = ∑ x, hs (F x) := by
  unfold hs
  rw [← (inIndex n X K d).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, inputMat_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem input_of_state (ρ : State (TensorPower (Letter X K d) n)) :
    ∃ F : Input (Fin n) X K (TensorPower (Letter X K d) n) d,
      ρ.matrix = inputMat F * (inputMat F)ᴴ ∧ ∑ x, hs (F x) = 1 := by
  refine ⟨unpack ρ.sqrtMatrix, ?_, ?_⟩
  · rw [input_unpack, ρ.sqrtMatrix_isHermitian.eq, ρ.sqrtMatrix_mul_self]
  · rw [← input_norm, input_unpack, ← hs_trace_re, ρ.sqrtMatrix_isHermitian.eq,
      ρ.sqrtMatrix_mul_self, ρ.trace_re_eq_one]

def inputState (F : Input (Fin n) X K P d) (hf : ∑ x, hs (F x) = 1) :
    State (TensorPower (Letter X K d) n) where
  matrix := inputMat F * (inputMat F)ᴴ
  pos := Matrix.posSemidef_self_mul_conjTranspose _
  trace_eq_one := by rw [← hs_trace, input_norm, hf, Complex.ofReal_one]

end QuantumCapacity.Compiler
end
