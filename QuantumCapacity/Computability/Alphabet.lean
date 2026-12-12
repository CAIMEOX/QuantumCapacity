import QuantumCapacity.Computability.Parameters
import QuantumCapacity.Source.Instance

/-! The input to each of the following programs is the raw finite datum.
No perfect strategy, proof of legality or promise bit reaches the program. -/
noncomputable section
namespace QuantumCapacity.Effective
open Source (Problem Raw)
open QGap.Perfect
open scoped Classical
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 1000000

variable {ι κ A B : Type} [Primcodable A] [Primcodable B] {s : ι → A} {t : κ → B}
  {p : ι → Problem}

def Input (s : ι → A) (p : ι → Problem) := Track s (fun i => (p i).val)

theorem Enum.nonempty {U : ι → Type} [∀ i, Catalogue (U i)] [∀ i, Numbering (U i)]
    [∀ i, Fintype (U i)] (h : Enum s U) : Decides s (fun i => Nonempty (U i)) :=
  ((Track.const 0).lt h.card).congr fun _ => Fintype.card_pos_iff

namespace Input

theorem raw : Input (fun p : Problem => p.val) id := Track.input _

theorem pull (h : Input s p) {u : κ → ι} (hu : Track t (fun i => s (u i))) :
    Input t (fun i => p (u i)) := Track.pull h hu

theorem up (h : Input s p) (U : ι → Type) [∀ i, Numbering (U i)] :
    Input (extend s U) (fun z => p z.1) := h.pull (u := Sigma.fst) (outer s U)

theorem subdomain (h : Input s p) (P : ι → Prop) :
    Input (fun i : Subtype P => s i.1) (fun i => p i.1) := Track.subdomain P h

theorem tests (h : Input s p) : Track s (fun i => (p i).T) := Track.fst h

theorem gap (h : Input s p) : RatExpr s (fun i => (p i).gap) :=
  (RatExpr.const 1).div ((RatExpr.const 2).mul (Track.snd h).rat)

theorem params (h : Input s p) : Parameters s (fun i => (p i).plan) :=
  h.tests.vocab.plan h.gap (fun i => (p i).gap_pos)

theorem H (h : Input s p) : Track s (fun i => (p i).H) := h.params.packing

theorem S (h : Input s p) : Enum s (fun i => Fin (p i).H) := Enum.fin h.H

theorem G (h : Input s p) : Enum s (fun i => (p i).G) := h.tests.generators

theorem SG (h : Input s p) : Enum s (fun i => Fin (p i).H × (p i).G) :=
  h.S.prod h.G

theorem C (h : Input s p) : Enum s (fun i => Bits (p i).plan.k) := h.params.k.bits

theorem Z (h : Input s p) : Enum s (fun i => QGapHash.Bits (Fin ((p i).plan.hash (p i).H))) :=
  h.params.hashBits h.H

theorem colors (h : Input s p) : Enum s (fun i => (p i).plan.Color (p i).I) :=
  h.params.colors h.tests.indices

theorem tables (h : Input s p) : Enum s (fun i => Source.Tables (p i).plan (p i).W) :=
  h.tests.vocab.tables h.colors

theorem paints (h : Input s p) :
    Enum s (fun i => Paint (p i).W ((p i).plan.Color (p i).I)) :=
  h.tests.vocab.prefs.arrow h.colors

theorem legal (h : Input s p)
    {z : ∀ i, Paint (p i).W ((p i).plan.Color (p i).I)} (hz : Known s z) :
    Decides s (fun i => (p i).plan.Legal (p i).W (p i).checks (p i).weights (z i)) := by
  let R := fun i => (p i).R
  have ht := h.tests.up R
  have hr := inner s R
  apply h.tests.rows.forall_
  exact (ht.positiveWeight (fun j => (p j.1).property.1) hr).imp
    (ht.formula hr ((h.tests.vocab.report hz).up R))

theorem nodes (h : Input s p) :
    Enum s (fun i => (p i).plan.Node (p i).W (p i).checks (p i).weights) := by
  apply h.paints.sub
  exact (h.up _).legal (inner s _)

theorem alphabet (h : Input s p) : Enum s (fun i => (p i).Alphabet) :=
  (h.S.arrow h.nodes).prod (h.SG.arrow (Enum.fixed s (Bool × Bool × Seed × Seed)))

theorem hasLetters (h : Input s p) : Decides s (fun i => Nonempty (p i).Alphabet) :=
  h.alphabet.nonempty

theorem hashes (h : Input s p) : Enum s (fun i => (p i).Hash) :=
  h.params.codes h.H

end Input
end QuantumCapacity.Effective
end
