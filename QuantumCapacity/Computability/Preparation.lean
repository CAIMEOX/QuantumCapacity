import QuantumCapacity.Computability.Packets
import QuantumCapacity.Computability.Elimination

/-! The two purification programs take only a letter and two basis
indices in addition to the original finite input. -/
noncomputable section
namespace QuantumCapacity.Effective
open Compiler
open Source (Problem)
open scoped Classical
set_option synthInstance.maxSize 30000
set_option maxHeartbeats 1200000

variable {ι κ A D : Type} [Primcodable A] [Primcodable D]
  {s : ι → A} {t : κ → D} {X B E : ι → Type}
  [∀ i, Numbering (X i)] [∀ i, Catalogue (X i)]
  [∀ i, Numbering (B i)] [∀ i, Catalogue (B i)]
  [∀ i, Numbering (E i)] [∀ i, Catalogue (E i)]

omit [∀ i, Numbering (B i)] in
theorem MatrixExpr.pull {M : ∀ i, Matrix (B i) (B i) ℂ} (h : MatrixExpr s M)
    {u : κ → ι} (hu : Track t (fun i => s (u i))) :
    MatrixExpr t (fun i => M (u i)) := by
  obtain ⟨m,hm,he⟩ := h
  exact ⟨_,hm.pull hu,fun _ => he _⟩

variable [∀ i, Fintype (B i)] [∀ i, Fintype (E i)]

structure Spaces (s : ι → A) (X B E : ι → Type)
    [∀ i, Numbering (X i)] [∀ i, Catalogue (X i)]
    [∀ i, Numbering (B i)] [∀ i, Catalogue (B i)]
    [∀ i, Numbering (E i)] [∀ i, Catalogue (E i)] : Prop where
  letters : Enum s X
  bob : Enum s B
  eve : Enum s E

structure Prepared (s : ι → A) (F : ∀ i, Signals (X i) (B i) (E i)) : Prop where
  spaces : Spaces s X B E
  U : CExpr (extend s (fun i => X i × B i × B i))
    (fun z => (F z.1).U z.2.1 z.2.2.1 z.2.2.2)
  V : CExpr (extend s (fun i => X i × E i × E i))
    (fun z => (F z.1).V z.2.1 z.2.2.1 z.2.2.2)

variable {F : ∀ i, Signals (X i) (B i) (E i)}

theorem Prepared.left (h : Prepared s F) {u : κ → ι} (hu : Track t (fun j => s (u j)))
    {x : ∀ j, X (u j)} {b c : ∀ j, B (u j)} (hx : Known t x) (hb : Known t b) (hc : Known t c) :
    CExpr t (fun j => (F (u j)).U (x j) (b j) (c j)) :=
  h.U.pull (f := fun j : κ => ⟨u j,x j,b j,c j⟩) (hu.pair (hx.pair (hb.pair hc)).code)

theorem Prepared.right (h : Prepared s F) {u : κ → ι} (hu : Track t (fun j => s (u j)))
    {x : ∀ j, X (u j)} {b c : ∀ j, E (u j)} (hx : Known t x) (hb : Known t b) (hc : Known t c) :
    CExpr t (fun j => (F (u j)).V (x j) (b j) (c j)) :=
  h.V.pull (f := fun j : κ => ⟨u j,x j,b j,c j⟩) (hu.pair (hx.pair (hb.pair hc)).code)

theorem Prepared.pull (h : Prepared s F) {u : κ → ι} (hu : Track t (fun j => s (u j))) :
    Prepared t (fun j => F (u j)) := by
  refine ⟨⟨h.spaces.letters.pull hu,h.spaces.bob.pull hu,h.spaces.eve.pull hu⟩,?_,?_⟩
  · let W := fun j => X (u j) × B (u j) × B (u j)
    have x := inner t W
    exact h.left (u := fun z : Σ j, W j => u z.1) (hu.up W) x.fst x.snd.fst x.snd.snd
  · let W := fun j => X (u j) × E (u j) × E (u j)
    have x := inner t W
    exact h.right (u := fun z : Σ j, W j => u z.1) (hu.up W) x.fst x.snd.fst x.snd.snd

theorem Prepared.up (h : Prepared s F) (U : ι → Type) [∀ i, Numbering (U i)] :
    Prepared (extend s U) (fun z => F z.1) := h.pull (u := Sigma.fst) (outer s U)

def signals (p : Problem) (m : p.Hash) : Signals p.Alphabet (Receive p) (Leak p) :=
  Signal.family p.plan (payload p m) (bases p)

namespace Input
variable {p : ι → Problem} {x : ∀ i, (p i).Alphabet} {m : ∀ i, (p i).Hash}

theorem bobGram (h : Input s p) (hm : Known s m) (hx : Known s x) :
    MatrixExpr s (fun i => Signal.receiver (p i).plan (payload (p i) (m i)) (x i)) := by
  let W := fun i => Receive (p i) × Receive (p i)
  have y := inner s W
  apply MatrixExpr.ofEntries h.bob
  exact (h.up W).receive (hm.up W) (hx.up W) y.fst y.snd

theorem eveGram (h : Input s p) (m : ∀ i, (p i).Hash) (hx : Known s x) :
    MatrixExpr s (fun i => (payload (p i) (m i)).zeta (p i).plan (x i)) := by
  let W := fun i => Leak (p i) × Leak (p i)
  have y := inner s W
  apply MatrixExpr.ofEntries h.eve
  exact (h.up W).leak (fun z => m z.1) (hx.up W) y.fst y.snd

theorem prepare (h : Input s p) (hm : Known s m) :
    Prepared s (fun i => signals (p i) (m i)) := by
  refine ⟨⟨h.alphabet,h.bob,h.eve⟩,?_,?_⟩
  · let W := fun i => (p i).Alphabet × Receive (p i) × Receive (p i)
    have y := inner s W
    have ht := h.up W
    exact (ht.bobGram (hm.up W) y.fst).factorEntry ht.bob y.snd.fst y.snd.snd
  · let W := fun i => (p i).Alphabet × Leak (p i) × Leak (p i)
    have y := inner s W
    have ht := h.up W
    exact (ht.eveGram (fun z => m z.1) y.fst).factorEntry ht.eve y.snd.fst y.snd.snd

end Input
#print axioms Input.prepare
end QuantumCapacity.Effective
end
