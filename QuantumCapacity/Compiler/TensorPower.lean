import QuantumCapacity.Coding.Tensor
import QuantumCapacity.Entropy.Basic
import QGapCompilerTensor

/-! The same flagged isometry is used at every position. There is no
classicalization of the input. Both sides get a copy of the random labels. -/
noncomputable section
namespace QuantumCapacity.Compiler
open QIT QGapCompiler
open scoped Matrix

variable {X B E F : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

abbrev word (A : Type) (n : ℕ) : (Fin n → A) ≃ TensorPower A n :=
  (tensorPowerEquiv n).symm

theorem repeated_entry (V : ReferenceIsometry X (B × E)) (n : ℕ)
    (b : Fin n → B) (e : Fin n → E) (x : Fin n → X) :
    (Coding.repeated V n).matrix (word B n b, word E n e) (word X n x) =
      ∏ i, V.matrix (b i,e i) (x i) := by
  induction n with
  | zero =>
    change (1:ℂ) = ∏ i, V.matrix (b i,e i) (x i)
    simp
  | succ n ih =>
    rw [Coding.repeated_succ, Fin.prod_univ_succ]
    exact congrArg (fun z => V.matrix (b 0,e 0) (x 0) * z)
      (ih (Fin.tail b) (Fin.tail e) (Fin.tail x))

def Isometry (a : F → B → E → X → ℂ) : Prop := ∀ i j,
  ∑ f, ∑ b, ∑ e, star (a f b e i) * a f b e j = if i = j then 1 else 0

def flaggedIso (a : F → B → E → X → ℂ) (h : Isometry a) :
    ReferenceIsometry X ((B × F) × (E × F)) where
  matrix := Matrix.of fun y i =>
    if y.1.2 = y.2.2 then a y.1.2 y.1.1 y.2.1 i else 0
  isometry := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, apply_ite star, star_zero, ite_mul, mul_ite, mul_zero, zero_mul,
      ite_true, Finset.sum_ite_eq, Finset.mem_univ, Matrix.one_apply]
    rw [Finset.sum_comm]
    simpa using h i j

def pairIndex {A G Y : Type} {n : ℕ} (e : A ≃ (Fin n → Y)) (g : G ≃ (Fin n → F)) :
    A × G ≃ TensorPower (Y × F) n :=
  ((Equiv.prodCongr e g).trans (packHK (Fin n) Y F)).trans (word _ n)

theorem flagged_entry (a : F → B → E → X → ℂ) (h : Isometry a)
    {n : ℕ} {I J G : Type} [DecidableEq G]
    (b : I ≃ (Fin n → B)) (e : J ≃ (Fin n → E)) (g : G ≃ (Fin n → F))
    (i : I) (j : J) (u v : G) (x : Fin n → X) :
    (Coding.repeated (flaggedIso a h) n).matrix (pairIndex b g (i,u), pairIndex e g (j,v))
      (word _ n x) =
        if u = v then ∏ k, a (g u k) (b i k) (e j k) (x k) else 0 := by
  have H := repeated_entry (flaggedIso a h) n
    (fun k => (b i k, g u k)) (fun k => (e j k, g v k)) x
  refine H.trans ?_
  simp only [flaggedIso, Matrix.of_apply, Finset.prod_ite_zero, Finset.mem_univ,
    forall_const, ← funext_iff, g.injective.eq_iff]

/-- Tensor input represented by an arbitrary rectangular purification. -/
theorem output_gram {P : Type} [Fintype P] (V : ReferenceIsometry X (B × E))
    (W : Matrix X P ℂ) (ρ : QIT.State X) (h : ρ.matrix = W * Wᴴ) :
    (V.outputChannel.applyState ρ).matrix =
      partialTraceB ((V.matrix * W) * (V.matrix * W)ᴴ) ∧
    (V.complementaryChannel.applyState ρ).matrix =
      partialTraceA ((V.matrix * W) * (V.matrix * W)ᴴ) := by
  change V.outputChannel.map ρ.matrix = _ ∧ V.complementaryChannel.map ρ.matrix = _
  rw [h, V.outputChannel_map, V.complementaryChannel_map]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, and_self]

end QuantumCapacity.Compiler
end
