import QuantumCapacity.Ordinary
import QuantumCapacity.Computability.Program

/-! Noncomputability of unassisted memoryless quantum capacity.

The input consists of the finite Choi expression table alone. The
approximation program may diverge away from the validity promise. The
reduction supplies one channel and a rational cut per Turing program.
All rates are in qubits per channel use. -/
namespace QuantumCapacity
open HaltingGameValue

/-- The uniform approximation problem on all valid algebraic inputs. -/
theorem not_uniform : ¬ UniformApproximation :=
  not_uniform_of_compiler gapCompiler

/-- More precisely, every program determines one valid input and one
rational threshold, with a two-bit margin in each direction. -/
theorem haltingReduction :
    ∃ f : Nat.Partrec.Code → ChoiCode × Fraction, Computable f ∧ ∀ c,
      ∃ N : (f c).1.System, (f c).1.Presents N ∧
        (HaltsOnEmptyInput c → (f c).2.value + 2 ≤ N.quantumCapacity) ∧
        (¬HaltsOnEmptyInput c → N.quantumCapacity + 2 < (f c).2.value) := by
  obtain ⟨T,K,hT,hK,h⟩ := finiteActionGap
  obtain ⟨f,hf,he⟩ := primitiveCompiler
  refine ⟨fun c => f (T c,K c),hf.to_comp.comp (hT.pair hK),fun c => ?_⟩
  obtain ⟨hw,hk,hp,hn⟩ := h c
  obtain ⟨N,hN,high,low⟩ := he ⟨(T c,K c),hw,hk⟩
  refine ⟨N,hN,fun hc => ?_,fun hc => low (hn hc)⟩
  obtain ⟨a,_,ha⟩ := hp hc
  exact high ⟨a,ha⟩

/-- Even a single fixed error budget of two qubits would compute a
separator. This program does not receive a precision parameter. -/
theorem not_two_bit_approximation :
    ¬ ∃ f : ChoiCode →. Fraction, Partrec f ∧
      ∀ (x : ChoiCode) (N : x.System), x.Presents N →
        ∃ r ∈ f x, |r.value - N.quantumCapacity| ≤ 2 := by
  rintro ⟨f,hf,h⟩
  obtain ⟨g,hg,he⟩ := haltingReduction
  choose N hn hp hl using he
  choose r hr ha using fun c => h (g c).1 (N c) (hn c)
  have hc : Computable r := (hf.comp (Computable.fst.comp hg)).of_eq_tot hr
  have ht := Fraction.computable_compareLE.comp (Computable.snd.comp hg) hc
  refine MIPRE.halting_undecidable (ComputablePred.computable_iff.mpr ⟨_,ht,?_⟩)
  funext c
  apply propext
  rw [Fraction.compareLE_iff]
  have hacc := abs_le.mp (ha c)
  constructor
  · intro hh
    linarith [hp c hh]
  · intro hh
    by_contra hnh
    linarith [hl c hnh]

#print axioms haltingReduction
#print axioms not_two_bit_approximation
#print axioms not_uniform

end QuantumCapacity
