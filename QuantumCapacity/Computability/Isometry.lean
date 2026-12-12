import QuantumCapacity.Computability.Systems

/-! Computing the exact amplitudes of the fixed isometry. The filter
amplitude contains a sum over the whole purification basis. Both flags
are present, with the equality check of the physical dilation. -/
noncomputable section
namespace QuantumCapacity.Effective
open Compiler
open scoped Classical
attribute [local instance] QGapCompiler.outcomeDecidableEq
set_option synthInstance.maxSize 30000
set_option maxHeartbeats 1800000

def setup {X B E : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Catalogue X]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] (F : Signals X B E) :=
  F.setup (order X).index

variable {ι A : Type} [Primcodable A] {s : ι → A} {X B E : ι → Type}
  [∀ i, Numbering (X i)] [∀ i, Catalogue (X i)] [∀ i, Fintype (X i)]
  [∀ i, Numbering (B i)] [∀ i, Catalogue (B i)] [∀ i, Fintype (B i)]
  [∀ i, Numbering (E i)] [∀ i, Catalogue (E i)] [∀ i, Fintype (E i)]
  [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
  [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (E i)]
  {F : ∀ i, Signals (X i) (B i) (E i)}

namespace Prepared

theorem bell (h : Prepared s F)
    {x : ∀ i, X i} {r c : ∀ i, KeySpace (X i)} (hx : Known s x) (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => QGapCompiler.bell (setup (F i)).c (x i) (r i) (c i)) := by
  have hv : Known s (fun i => (order (X i)).index (x i)) := hx.pos h.spaces.letters
  have ht := (hr.zadd hc h.spaces.letters.card).eq hv.zfin
  exact Written.ite ht (RExpr.nat h.spaces.keys.card).inv.sqrt.complex CExpr.zero

theorem site (h : Prepared s F) {x : ∀ i, X i}
    {e : ∀ i, E i × KeySpace (X i)} {b : ∀ i, B i × KeySpace (X i)}
    {j : ∀ i, E i × B i}
    (hx : Known s x) (he : Known s e) (hb : Known s b) (hj : Known s j) :
    CExpr s (fun i => QGapCompiler.site (setup (F i)).c (F i).U (F i).V (x i) (e i) (b i,j i)) :=
  ((h.right (u := id) (Track.input s) hx he.fst hj.fst).mul
    (h.left (u := id) (Track.input s) hx hb.fst hj.snd)).mul (h.bell hx he.snd hb.snd)

theorem row (h : Prepared s F) {o : ∀ i, Outcomes (X i) (B i) (E i)}
    {y : ∀ i, YSpace (X i) (B i) (E i)} {x : ∀ i, Columns (X i) (B i) (E i)}
    (ho : Known s o) (hy : Known s y) (hx : Known s x) :
    CExpr s (fun i => QGapDesign.dilation QGapDesign.weight (QGapDesign.rows (setup (F i)).f)
      (Fintype.card (JSpace (B i) (E i))) (o i) (y i) (o i) (x i)) := by
  have hv := ho.snd.fst.perm h.spaces.cols hx
  exact ho.dilation h.spaces.cols h.spaces.J (fun i => (setup (F i)).f) hx hy
    (hv.snd.fst.pair (hv.fst.pair hv.snd.snd))

theorem filter (h : Prepared s F) {o : ∀ i, Outcomes (X i) (B i) (E i)}
    {y : ∀ i, YSpace (X i) (B i) (E i)} {k : ∀ i, KSpace (X i) (B i) (E i)}
    {x : ∀ i, X i} {e : ∀ i, E i × KeySpace (X i)} {b : ∀ i, B i × KeySpace (X i)}
    (ho : Known s o) (hy : Known s y) (hk : Known s k)
    (hx : Known s x) (he : Known s e) (hb : Known s b) :
    CExpr s (fun i => QGapCompiler.filtered QGapDesign.weight (QGapDesign.rows (setup (F i)).f)
      (Fintype.card (JSpace (B i) (E i))) (o i) (y i) (k i)
      (fun j => QGapCompiler.site (setup (F i)).c (F i).U (F i).V (x i) (e i) (b i,j))) := by
  let W := fun i => E i × B i
  have v := inner s W
  have hd := h.up W
  unfold QGapCompiler.filtered
  apply CExpr.sum h.spaces.H
  exact (hd.row (ho.up W) (hy.up W) (v.pair (hk.up W))).mul
    (hd.site (hx.up W) (he.up W) (hb.up W) v)

theorem cell (h : Prepared s F) {x : ∀ i, In (X i) (B i) (E i)}
    {b : ∀ i, Out (X i) (B i) (E i)} {e : ∀ i, Environment (X i) (B i) (E i)}
    (hx : Known s x) (hb : Known s b) (he : Known s e) :
    CExpr s (fun i => QGapCompiler.cell QGapDesign.weight (QGapDesign.rows (setup (F i)).f)
      (Fintype.card (JSpace (B i) (E i)))
      (QGapCompiler.site (setup (F i)).c (F i).U (F i).V)
      (b i).2.1 (b i).2.2 (e i).1 (b i).1.1.1 (b i).1.1.2 (b i).1.2 (x i)) := by
  have ht := h.spaces.letters.tableAmp h.spaces.weyl (fun i => (b i).2.1)
  have hr := h.filter hb.snd.snd hb.fst.snd hx.snd.snd hx.fst he.fst hb.fst.fst.fst
  have hu := hb.snd.fst.channelU h.spaces.weyl h.spaces.letters hx.fst hb.fst.fst.snd hx.snd.fst
  exact ht.mul (hr.mul hu)

variable [∀ i, Nonempty (B i)] [∀ i, Nonempty (E i)]

theorem amplitude (h : Prepared s F) {x : ∀ i, In (X i) (B i) (E i)}
    {b : ∀ i, Out (X i) (B i) (E i)} {e : ∀ i, Environment (X i) (B i) (E i)}
    (hx : Known s x) (hb : Known s b) (he : Known s e) :
    CExpr s (fun i => ((setup (F i)).isometry (weylSize (X i) (E i))).matrix
      (b i,e i) (x i)) :=
  Written.ite (hb.snd.eq he.snd) (h.cell hx hb he) CExpr.zero

theorem entry (h : Prepared s F) {x y : ∀ i, In (X i) (B i) (E i)}
    {b c : ∀ i, Out (X i) (B i) (E i)}
    (hx : Known s x) (hy : Known s y) (hb : Known s b) (hc : Known s c) :
    CExpr s (fun i => Coding.entry ((F i).channel (order (X i)).index) (x i) (y i) (b i) (c i)) := by
  let W := fun i => Environment (X i) (B i) (E i)
  have hd := h.up W
  have he := inner s W
  let V := fun i => (setup (F i)).isometry (weylSize (X i) (E i))
  have hh : CExpr s (fun i => ∑ e, (V i).matrix (b i,e) (x i) *
      star ((V i).matrix (c i,e) (y i))) := by
    apply CExpr.sum h.spaces.environment
    exact (hd.amplitude (hx.up W) (hb.up W) he).mul (hd.amplitude (hy.up W) (hc.up W) he).star
  exact hh.congr fun i => (Coding.entry_output (V i) _ _ _ _).symm

end Prepared
#print axioms Prepared.entry
end QuantumCapacity.Effective
end
