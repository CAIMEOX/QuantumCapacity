import QuantumCapacity.Computability.Hash

/-! Concrete orders for the alphabet construction. The enumeration of
tables and the order of the packed sites are fixed by the raw input.
Only their ranks are used, never a potentially noncomputable Fintype
equivalence from a semantic proof. -/
noncomputable section
namespace QuantumCapacity.Effective
open QGap.Readback QGap.Perfect
open Source (Problem Tables indexedRep)
open scoped Classical
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 1000000
variable {ι A : Type} [Primcodable A] {s : ι → A} {p : ι → Problem}

theorem Known.unindex {U : ι → Type} [∀ i, Catalogue (U i)] [∀ i, Numbering (U i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {j : ∀ i, Fin (Fintype.card (U i))} (h : Known s j) (e : Enum s U) :
    Known s (fun i => (order (U i)).index.symm (j i)) := by
  refine (e.keys.read h.fin 0).congr fun i => ?_
  let x := (order (U i)).index.symm (j i)
  have he : (names (U i)).idxOf (name x) = (j i).val := by
    rw [position,show (order (U i)).index x = j i from Equiv.apply_symm_apply ..]
  rw [← he,List.getD_eq_getElem?_getD,List.getElem?_idxOf
    ((names_iff (A := U i)).mpr ⟨x,rfl⟩)]
  rfl

theorem siteCard (p : Problem) :
    p.H * p.plan.d = Fintype.card (Fin p.H × p.G) := by
  rw [Fintype.card_prod,Fintype.card_fin,p.fits.1]

def coordinates (p : Problem) : p.Rank where
  rank := (order _).index
  slot := (finCongr (siteCard p)).trans (order _).index.symm

def payload (p : Problem) (m : p.Hash) :=
  (coordinates p).data p.checks p.weights m

theorem RatExpr.indexed {n k : ι → ℕ} {v : ι → Seed} (hn : Track s n) (hk : Track s k)
    (hv : Known s v) : RatExpr s (fun i => indexedRep (n i) (k i) (v i)) := by
  have t := (hk.rat.add (.const 1)).div ((RatExpr.const 4).mul (hn.rat.add (.const 1)))
  have r := Written.ite hv.fst.bool.isTrue t (t.add (.const (1/4)))
  exact Written.ite hv.snd.bool.isTrue ((RatExpr.const (1/2)).add r) ((RatExpr.const (1/2)).sub r)

namespace Input

variable {x : ∀ i, (p i).Alphabet} {j : ∀ i, Fin (p i).H × (p i).G}
  {m : ∀ i, (p i).Hash}

theorem slot (h : Input s p) {y : ∀ i, Fin ((p i).H * (p i).plan.d)} (hy : Known s y) :
    Known s (fun i => (coordinates (p i)).slot (y i)) := by
  have hc : Known s (fun i => finCongr (siteCard (p i)) (y i)) := hy.fin
  exact hc.unindex h.SG

theorem parse (h : Input s p) (hx : Known s x)
    {k : ∀ i, Fin (p i).H} (hk : Known s k)
    {w : ∀ i, Word (p i).G} (hw : Known s w) (hm : ∀ i, w i ∈ prefixes (p i).W) :
    Known s (fun i => (p i).plan.parse (x i) (w i) (k i)) :=
  h.tests.vocab.paint (hx.fst.app h.S hk).val hw hm

theorem bothTables (h : Input s p) (hx : Known s x) (hj : Known s j) :
    Known s (fun i => leftTable (p i).W ((p i).plan.parse (x i)) (j i)) ∧
    Known s (fun i => rightTable (p i).W ((p i).plan.parse (x i)) (j i)) := by
  let U := fun i => Slot (p i).W (j i).2
  let V := fun i (g : (p i).G) => Slot (p i).W g → (p i).plan.Color (p i).I
  have es := h.tests.vocab.slots hj.snd
  have z := (inner s U).slotPair
  have hbefore := (h.up U).parse (hx.up U) (hj.fst.up U) z.fst
    (fun i => mem_prefixes (used_prev i.2.active))
  have hafter := (h.up U).parse (hx.up U) (hj.fst.up U) (z.fst.push ((hj.snd.up U).pair z.snd))
    (fun i => mem_prefixes i.2.active)
  constructor
  · unfold leftTable
    apply hj.snd.sigma (V := V)
    apply es.pi
    exact z.snd.bool.isTrue.choose hafter hbefore
  · unfold rightTable
    apply hj.snd.sigma (V := V)
    apply es.pi
    exact z.snd.bool.isTrue.choose hbefore hafter

theorem representative (h : Input s p)
    {b : ∀ i, Tables (p i).plan (p i).W} {r : ι → Seed}
    (hb : Known s b) (hr : Known s r) :
    RatExpr s (fun i => rep ((coordinates (p i)).rename (b i)) (r i)) :=
  (RatExpr.indexed h.tables.card (hb.pos h.tables) hr).congr
    fun i => ((coordinates (p i)).rep_eq (b i) (r i)).symm

theorem Xbit (h : Input s p) (m : ∀ i, (p i).Hash) (hx : Known s x) (hj : Known s j) :
    Known s (fun i => (payload (p i) (m i)).Xbit (x i) (j i)) :=
  (hx.snd.app h.SG hj).fst

theorem Ybit (h : Input s p) (m : ∀ i, (p i).Hash) (hx : Known s x) (hj : Known s j) :
    Known s (fun i => (payload (p i) (m i)).Ybit (x i) (j i)) :=
  (hx.snd.app h.SG hj).snd.fst

theorem u (h : Input s p) (m : ∀ i, (p i).Hash) (hx : Known s x) (hj : Known s j) :
    RatExpr s (fun i => (payload (p i) (m i)).u (x i) (j i)) :=
  h.representative (h.bothTables hx hj).1 (hx.snd.app h.SG hj).snd.snd.fst

theorem v (h : Input s p) (m : ∀ i, (p i).Hash) (hx : Known s x) (hj : Known s j) :
    RatExpr s (fun i => (payload (p i) (m i)).v (x i) (j i)) :=
  h.representative (h.bothTables hx hj).2 (hx.snd.app h.SG hj).snd.snd.snd

private theorem rootMem {I G : Type} [Fintype I] (W : I → Word G) :
    [] ∈ prefixes W := Finset.mem_insert_self ..

theorem roots (h : Input s p) (m : ∀ i, (p i).Hash) (hx : Known s x) :
    Known s (fun i => (payload (p i) (m i)).root (x i)) := by
  let U := fun i => Fin (p i).H
  apply h.S.pi
  exact ((h.up U).parse (hx.up U) (inner s U) Known.nil (fun _ => rootMem _)).fst

theorem hashValue (h : Input s p) (hm : Known s m) (hx : Known s x) :
    Known s (fun i => (payload (p i) (m i)).hash ((payload (p i) (m i)).Xbit (x i))) := by
  let I := fun i => Fin ((p i).H * (p i).plan.d)
  have e := Enum.fin (h.H.mul h.params.d)
  have f := Enum.fin (h.params.hash h.H)
  have hs := (h.up I).slot (inner s I)
  have hb := (h.up I).Xbit (fun z => m z.1) (hx.up I) hs
  have hr : Known s (fun i j => bitRecode ((payload (p i) (m i)).Xbit (x i)
      ((coordinates (p i)).slot j))) := by
    apply e.pi
    exact hb.bool.isTrue.choose (.fixed 0) (.fixed 1)
  exact hm.applyCode hr e f

end Input
end QuantumCapacity.Effective
end
