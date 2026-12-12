import QuantumCapacity.Computability.Rows

/-! Explicit finite systems used by the one-call channel. Sizes are
known before choosing any code for the eventual capacity lower bound. -/
noncomputable section
namespace QuantumCapacity.Effective
open Compiler
open scoped Classical
set_option synthInstance.maxSize 16000
set_option maxHeartbeats 1200000

abbrev Columns (X B E : Type) [Fintype X] [Fintype B] [Fintype E] :=
  (E × B) × KSpace X B E
abbrev Outcomes (X B E : Type) [Fintype X] [Fintype B] [Fintype E] :=
  QGapDesign.Outcome (Columns X B E) (JSpace B E)
abbrev Labels (X B E : Type) [Fintype X] [Fintype B] [Fintype E] :=
  Flags X (Outcomes X B E) (weylSize X E)
abbrev Environment (X B E : Type) [Fintype X] [Fintype B] [Fintype E] :=
  (E × KeySpace X) × Labels X B E

variable {ι A : Type} [Primcodable A] {s : ι → A} {X B E : ι → Type}
  [∀ i, Numbering (X i)] [∀ i, Catalogue (X i)] [∀ i, Fintype (X i)]
  [∀ i, Numbering (B i)] [∀ i, Catalogue (B i)] [∀ i, Fintype (B i)]
  [∀ i, Numbering (E i)] [∀ i, Catalogue (E i)] [∀ i, Fintype (E i)]

namespace Spaces

omit [∀ i, Fintype (B i)] in
theorem weyl (h : Spaces s X B E) : Track s (fun i => weylSize (X i) (E i)) :=
  (h.eve.card.mul h.letters.card).dim ((Track.const 2).mul h.letters.card)

omit [∀ i, Fintype (X i)] [∀ i, Fintype (B i)] [∀ i, Fintype (E i)] in
theorem H (h : Spaces s X B E) : Enum s (fun i => E i × B i) := h.eve.prod h.bob

theorem Y (h : Spaces s X B E) :
    Enum s (fun i => YSpace (X i) (B i) (E i)) :=
  Enum.fin ((h.eve.card.mul h.letters.card).dim h.H.card.width)

omit [∀ i, Fintype (X i)] in
theorem J (h : Spaces s X B E) : Enum s (fun i => JSpace (B i) (E i)) :=
  h.H.prod (Enum.fin h.H.card.succ)

theorem K (h : Spaces s X B E) : Enum s (fun i => KSpace (X i) (B i) (E i)) :=
  h.Y.prod (Enum.fin h.H.card.succ)

theorem cols (h : Spaces s X B E) : Enum s (fun i => Columns (X i) (B i) (E i)) :=
  h.H.prod h.K

theorem labels (h : Spaces s X B E) : Enum s (fun i => Labels (X i) (B i) (E i)) :=
  (h.letters.tables h.weyl).prod (h.cols.outcomes h.J)

theorem domain (h : Spaces s X B E) : Enum s (fun i => In (X i) (B i) (E i)) :=
  h.letters.prod ((Enum.zmod h.weyl).prod h.K)

variable [∀ i, Nonempty (X i)]

omit [∀ i, Fintype (B i)] [∀ i, Fintype (E i)] in
theorem keys (h : Spaces s X B E) : Enum s (fun i => KeySpace (X i)) :=
  Enum.zmod h.letters.card

theorem codomain (h : Spaces s X B E) : Enum s (fun i => Out (X i) (B i) (E i)) :=
  (((h.bob.prod h.keys).prod (Enum.zmod h.weyl)).prod h.Y).prod h.labels

theorem environment (h : Spaces s X B E) : Enum s (fun i => Environment (X i) (B i) (E i)) :=
  (h.eve.prod h.keys).prod h.labels

end Spaces

theorem Known.zfin {n : ι → ℕ} [∀ i, NeZero (n i)] {x : ∀ i, Fin (n i)} (hx : Known s x) :
    Known s (fun i => ZMod.finEquiv (n i) (x i)) := by
  have he (k : ℕ) [NeZero k] (v : Fin k) : v.val = (ZMod.finEquiv k v).val := by
    cases k with
    | zero => exact Fin.elim0 v
    | succ k => rfl
  exact hx.fin.congr fun i => he _ (x i)

end QuantumCapacity.Effective
end
