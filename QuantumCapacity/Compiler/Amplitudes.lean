import QuantumCapacity.Compiler.Indices

/-! Contract the matrix of the genuine tensor power against an arbitrary
purification. Off-diagonal input terms and both copies of every flag are
retained until the two marginal calculations. -/
noncomputable section
namespace QuantumCapacity.Compiler
open QIT QGapCompiler
open scoped Matrix
attribute [local instance] QGapCompiler.outcomeDecidableEq
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

abbrev Measures (B E K J : Type) := QGapDesign.Outcome ((E × B) × K) J
abbrev Records (n : ℕ) (X B E K J : Type) (d : ℕ) := Tags n X (Measures B E K J) d

def bobCoord (X A B E K Y J : Type) (d n : ℕ) :
    BobSide (Fin n) B A Y d × Records n X B E K J d ≃ TensorPower (Bob X A B E K Y J d) n :=
  pairIndex (bodyIndex n B A Y d) (tagIndex _ _ _ _)

def eveCoord (X A B E K J : Type) (d n : ℕ) :
    Tagged (Fin n) E A × Records n X B E K J d ≃ TensorPower (Eve X A B E K J d) n :=
  pairIndex (packHK (Fin n) E A) (tagIndex _ _ _ _)

namespace Data

variable {X A B E K Y J : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
  [Nonempty J]
variable (D : Data X A B E K Y J) {d n : ℕ} [NeZero d] {P : Type} [Fintype P]

theorem tensor_element (b : BobSide (Fin n) B A Y d) (e : Tagged (Fin n) E A)
    (s t : Records n X B E K J d) (k : Fin n → K) (x : Fin n → X) (z : Fin n → ZMod d) :
    (Coding.repeated (D.isometry d) n).matrix
      (bobCoord X A B E K Y J d n (b,s), eveCoord X A B E K J d n (e,t))
      (inIndex n X K d (k,x,z)) =
    if s = t then
      ∏ i, QGapCompiler.cell QGapDesign.weight (QGapDesign.rows D.f) (Fintype.card J)
        (site D.c D.U D.V) (tablesEquiv (Fin n) X d s.1 i) (s.2 i)
          (e.1 i,e.2 i) (b.1.1.1 i,b.1.1.2 i) (b.1.2 i) (b.2 i) (x i,z i,k i)
    else 0 := by
  exact flagged_entry _ (amplitude_iso d (fun _ => by unfold QGapDesign.weight; positivity)
    (by positivity) (QGapDesign.first D.f) _ (site_orth D.c D.inj D.hu D.hv))
      (bodyIndex n B A Y d) (packHK (Fin n) E A) (tagIndex n X (Measures B E K J) d)
      b e s t (fun i => (x i,z i,k i))

omit [Fintype P] in
theorem contracted (F : Input (Fin n) X K P d)
    (b : BobSide (Fin n) B A Y d) (e : Tagged (Fin n) E A)
    (s t : Records n X B E K J d) (p : P) :
    ((Coding.repeated (D.isometry d) n).matrix * inputMat F)
      (bobCoord X A B E K Y J d n (b,s), eveCoord X A B E K J d n (e,t)) p =
    if s = t then
      network QGapDesign.weight (QGapDesign.rows D.f) (Fintype.card J) D.c D.U D.V
        F s.1 s.2 e b.1.1 b.1.2 b.2 p
    else 0 := by
  rw [Matrix.mul_apply, ← (inIndex n X K d).sum_comp]
  simp only [Fintype.sum_prod_type, D.tensor_element, inputMat_apply]
  by_cases h : s = t
  · simp only [ite_eq_left h, network]
  · simp [h]

/-- The actual n-use output and complementary output, in the bases used by
the block-diagonal formula. -/
theorem marginals (F : Input (Fin n) X K P d)
    (ρ : State (TensorPower (Letter X K d) n)) (h : ρ.matrix = inputMat F * (inputMat F)ᴴ) :
    let W := Coding.repeated (D.isometry d) n
    let b := bobCoord X A B E K Y J d n
    let e := eveCoord X A B E K J d n
    ((W.outputChannel.applyState ρ).matrix.submatrix b b =
      output (bobNetwork QGapDesign.weight (QGapDesign.rows D.f) (Fintype.card J) D.c D.U D.V F)) ∧
    ((W.complementaryChannel.applyState ρ).matrix.submatrix e e =
      output (eveNetwork QGapDesign.weight (QGapDesign.rows D.f) (Fintype.card J) D.c D.U D.V F)) := by
  intro W b e
  obtain ⟨hb,he⟩ := output_gram W (inputMat F) ρ h
  rw [hb,he]
  constructor
  · exact trace_flagged b e (Equiv.refl _) _
      (fun s => bobNetwork QGapDesign.weight (QGapDesign.rows D.f) (Fintype.card J)
        D.c D.U D.V F s.1 s.2) (D.contracted F)
  · exact trace_flagged_other b e (eveColumn n B A Y P d) _
      (fun s => eveNetwork QGapDesign.weight (QGapDesign.rows D.f) (Fintype.card J)
        D.c D.U D.V F s.1 s.2) (D.contracted F)

theorem info_eq_entropy [DecidableEq P] (F : Input (Fin n) X K P d)
    (ρ : State (TensorPower (Letter X K d) n)) (h : ρ.matrix = inputMat F * (inputMat F)ᴴ) :
    let W := Coding.repeated (D.isometry d) n
    bits (info D.f (signals (Fin n) D.c D.U D.V) F) =
      (W.outputChannel.applyState ρ).vonNeumann -
      (W.complementaryChannel.applyState ρ).vonNeumann := by
  intro W
  obtain ⟨hb,he⟩ := D.marginals F ρ h
  rw [info_cells, ← hb, ← he, bits, sub_div]
  exact congrArg₂ (· - ·) (Entropy.S_reindex _ _) (Entropy.S_reindex _ _)

end Data
end QuantumCapacity.Compiler
end
