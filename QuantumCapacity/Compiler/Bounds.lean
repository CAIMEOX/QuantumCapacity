import QuantumCapacity.Compiler.Amplitudes
import QuantumCapacity.Coding.Theorem

/-! Q39 and Q40 for the operational capacity of one and the same channel.
The lower bound chooses one diagonal input at a single length. The upper
bound ranges over all input states and lengths, including entanglement
across the auxiliary ports. All quantities in this interface are in bits. -/
noncomputable section
namespace QuantumCapacity.Compiler
open QIT QGapCompiler QGapCollision
open scoped Matrix
attribute [local instance] QGapCompiler.outcomeDecidableEq
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

def overhead (d y : ℕ) := bits (Real.log d) + bits (Real.log y)
def upperLoss (m d e L y : ℕ) (s z : ℝ) := bits (penalty m d e s) + bits (loss e L y z)
def lowerLoss (h L : ℕ) := bits (Real.log (1 + (h:ℝ)^2 / L))

namespace Data
variable {X A B E K Y J : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
  [Nonempty J]
variable (D : Data X A B E K Y J) (d : ℕ) [NeZero d] {n : ℕ}

def signal (p : (Fin n → X) → ℝ) : ℝ :=
  bits (ideal p (fun x => D.U x * (D.U x)ᴴ) (fun x => D.V x * (D.V x)ᴴ))

variable [Nonempty Y] [Nonempty E]

/-- A joint input determines a single law on whole words, with no
independence condition on the letters. -/
theorem upper_input (hJ : 2 ≤ Fintype.card J) {s z : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (ρ : State (TensorPower (Letter X K d) n)) :
    let W := Coding.repeated (D.isometry d) n
    ∃ p : (Fin n → X) → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
      (W.outputChannel.applyState ρ).vonNeumann -
        (W.complementaryChannel.applyState ρ).vonNeumann ≤
          D.signal p + n * (overhead d (Fintype.card Y) +
            upperLoss (Fintype.card X) d (Fintype.card E * Fintype.card A)
              (Fintype.card J) (Fintype.card Y) s z) := by
  intro W
  obtain ⟨F, hF, hf⟩ := input_of_state ρ
  refine ⟨fun a => QGapCollision.hs (F a), fun a => hs_nonneg _, hf, ?_⟩
  have he : Fintype.card (Tagged (Fin n) E A) =
      (Fintype.card E * Fintype.card A) ^ Fintype.card (Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, mul_pow]
  have h := q39 D.f hJ (signals (Fin n) D.c D.U D.V) (signals_orth D.c D.inj D.hu D.hv)
    F hf _ he (by positivity) s z hs.1 hs.2 hz.1 hz.2
  rw [D.info_eq_entropy F ρ hF,
    score_signals D.c D.hu D.hv (fun a => hs_nonneg (F a)) hf, Fintype.card_fin] at h
  exact h.trans_eq (by unfold signal overhead upperLoss; rw [add_assoc (_ + _) _ _])

variable [Nonempty X] [Nonempty K]

omit [Nonempty E] in
/-- The same single-use isometry works for all laws, at every positive
blocklength. Payload support on X can be an arbitrary correlated law. -/
theorem lower (hJ : 2 ≤ Fintype.card J) (hn : 0 < n) (p : (Fin n → X) → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a = 1) :
    D.signal p / (n:ℝ) + overhead d (Fintype.card Y) -
      lowerLoss (Fintype.card (E × B)) (Fintype.card J) ≤
        (D.channel d).quantumCapacity := by
  obtain ⟨hf,hh⟩ := q40 D.f hJ (signals (Fin n) D.c D.U D.V)
    (signals_orth D.c D.inj D.hu D.hv) d p hp hp'
  let F := honest K d p
  let ρ := inputState F hf
  rw [D.info_eq_entropy F ρ rfl, score_signals D.c D.hu D.hv hp hp', Fintype.card_fin] at hh
  have h := Coding.capacity_lower (D.channel d) hn (Coding.repeated (D.isometry d) n)
    (Coding.repeated_output _ n) ρ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine le_trans ?_ ((div_le_div_of_nonneg_right hh hn'.le).trans h)
  rw [add_div, mul_div_cancel_left₀ _ hn'.ne']
  unfold signal overhead lowerLoss
  exact (add_sub_assoc _ _ _).le

/-- A universal bound for the signal entropy difference excludes arbitrary
transmission codes, including those whose encoder is not isometric. -/
theorem upper (hJ : 2 ≤ Fintype.card J) {s z : ℝ}
    (hs : s ∈ Set.Ioo (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1) (q : ℝ)
    (h : ∀ n : ℕ, 0 < n → ∀ p : (Fin n → X) → ℝ,
      (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → D.signal p ≤ n * q) :
    (D.channel d).quantumCapacity ≤ q + overhead d (Fintype.card Y) +
      upperLoss (Fintype.card X) d (Fintype.card E * Fintype.card A)
        (Fintype.card J) (Fintype.card Y) s z := by
  apply Coding.capacity_upper
  intro n hn
  refine ⟨_,inferInstance,inferInstance,Coding.repeated (D.isometry d) n,
    Coding.repeated_output _ n,fun ρ => ?_⟩
  obtain ⟨p,hp,ht,hu⟩ := D.upper_input d hJ hs hz ρ
  refine hu.trans ?_
  rw [add_assoc q, add_mul, mul_comm q, mul_comm (_ + _) (n:ℝ)]
  exact add_le_add (h n hn p hp ht) le_rfl

end Data
end QuantumCapacity.Compiler
end
