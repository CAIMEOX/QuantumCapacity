import QGapOperationalRound

/-! Primitive recursiveness of the full row-major postprocessor,
relative only to the real-part sign predicate on finite scalar codes. -/
noncomputable section
namespace QuantumCapacity.Grid
open QGapCompiler Effective
open scoped ComplexOrder

variable {ι A : Type} [Primcodable A] {s : ι → A}
  {x : ι → ChoiCode} {i j : ∀ a, (x a).In} {k l : ∀ a, (x a).Out}

theorem times_track (hx : Track s x) : Track s (fun a => margin (x a)) := by
  have hd := hx.snd.fst.succ
  have hn := hx.fst.succ.mul hd
  simp only [margin, Rational.budget, Fintype.card_prod, ChoiCode.In, ChoiCode.Out, Fintype.card_fin]
  exact ((hn.pow (.const 2)).mul ((Track.const 2).add hn)).mul
    (((Track.const 32).mul hd).pow (.const 2))

theorem steps_track (hx : Track s x) : Track s (fun a => steps (x a)) := by
  have hd := hx.snd.fst.succ
  have hn := hx.fst.succ.mul hd
  simp only [steps, Rational.resolution, Fintype.card_prod, ChoiCode.In, ChoiCode.Out,
    Fintype.card_fin]
  exact (((Track.const 4).mul (times_track hx)).mul hn).mul ((Track.const 1).add hd)

theorem raw_track (h : RealSign) (hx : Track s x) (hi : Known s i) (hk : Known s k)
    (hj : Known s j) (hl : Known s l) : Track s (fun a => raw (x a) (i a) (k a) (j a) (l a)) := by
  have hd := hx.snd.fst.succ
  have ha := hx.fst.succ
  have idx := (((((hi.fin.mul hd).add hk.fin).mul ha).add hj.fin).mul hd).add hl.fin
  simp only [raw, ChoiCode.In, Fintype.card_fin]
  exact nearby_track h (hx.snd.snd.read idx 0) (steps_track hx) ha

theorem repaired_track (h : RealSign) (hx : Track s x) (hi : Known s i) (hk : Known s k)
    (hj : Known s j) (hl : Known s l) :
    Track s (fun a => repaired (x a) (i a) (k a) (j a) (l a)) := by
  let B := fun a => (x a).Out
  have he : Enum s B := Enum.fin hx.snd.fst.succ
  have hs := he.tabulate (fun a t => raw (x a) (i a) t (j a) t)
    (raw_track h (hx.up B) (hi.up B) (inner s B) (hj.up B) (inner s B))
  have hz : Known s (fun a => (0 : (x a).Out)) := Track.const 0
  have hg := ((hk.eq hz).and (hl.eq hz))
  have ht := ((hi.eq hj).ite ((Track.const 2).mul (steps_track hx)) (.const 0)).map nat_primrec
  have hc := ht.app ((hs.map sum_primrec).map neg_primrec) plus_primrec
  exact (raw_track h hx hi hk hj hl).app (hg.ite hc (.const (nat 0))) plus_primrec

theorem entry_track (h : RealSign) (hx : Track s x) (hi : Known s i) (hk : Known s k)
    (hj : Known s j) (hl : Known s l) :
    Track s (fun a => roundedEntry (x a) (i a) (k a) (j a) (l a)) := by
  have ht := (Track.const 2).mul (steps_track hx)
  have hr := times_track hx
  have hd : Track s (fun a => Fintype.card (x a).Out) := (Enum.fin hx.snd.fst.succ).card
  have h₁ := hr.app (repaired_track h hx hi hk hj hl) scale_primrec
  have h₂ := (((hi.eq hj).and (hk.eq hl)).ite ht (.const 0)).map nat_primrec
  exact (h₁.app h₂ plus_primrec).app (ht.mul (hr.add hd)) divide_primrec

theorem rows_track (h : RealSign) (hx : Track s x) (hi : Known s i) (hk : Known s k)
    (hj : Known s j) :
    Track s (fun a => (items (x a).Out).map (roundedEntry (x a) (i a) (k a) (j a))) := by
  let B := fun a => (x a).Out
  have he : Enum s B := Enum.fin hx.snd.fst.succ
  exact he.tabulate (fun a => roundedEntry (x a) (i a) (k a) (j a))
    (entry_track h (hx.up B) (hi.up B) (hk.up B) (hj.up B) (inner s B))

theorem block_track (h : RealSign) (hx : Track s x) (hi : Known s i) (hk : Known s k) :
    Track s (fun a => (items (x a).In).flatMap fun j =>
      (items (x a).Out).map (roundedEntry (x a) (i a) (k a) j)) := by
  let U := fun a => (x a).In
  have he : Enum s U := Enum.fin hx.fst.succ
  exact he.each (fun a j => (items (x a).Out).map (roundedEntry (x a) (i a) (k a) j))
    (rows_track h (hx.up U) (hi.up U) (hk.up U) (inner s U))

theorem slab_track (h : RealSign) (hx : Track s x) (hi : Known s i) :
    Track s (fun a => (items (x a).Out).flatMap fun k =>
      (items (x a).In).flatMap fun j =>
      (items (x a).Out).map (roundedEntry (x a) (i a) k j)) := by
  let B := fun a => (x a).Out
  have he : Enum s B := Enum.fin hx.snd.fst.succ
  exact he.each (fun a k => (items (x a).In).flatMap fun j =>
      (items (x a).Out).map (roundedEntry (x a) (i a) k j))
    (block_track h (hx.up B) (hi.up B) (inner s B))

theorem round_track (h : RealSign) (hx : Track s x) : Track s (fun a => round (x a)) := by
  let U := fun a => (x a).In
  have he : Enum s U := Enum.fin hx.fst.succ
  have data := he.each (fun a i => (items (x a).Out).flatMap fun k =>
      (items (x a).In).flatMap fun j =>
      (items (x a).Out).map (roundedEntry (x a) i k j))
    (slab_track h (hx.up U) (inner s U))
  exact hx.fst.pair (hx.snd.fst.pair data)

theorem round_primrec
    (h : PrimrecPred (fun s : ScalarCode => 0 ≤ (ScalarCode.value s).re)) :
    Primrec round := by
  obtain ⟨f,hf,he⟩ := round_track h (Track.input (id : ChoiCode → ChoiCode))
  exact hf.of_eq he

theorem embed_primrec : Primrec embed := by
  open Primrec in
  exact fst.pair ((fst.comp snd).pair
    (Primrec.list_map (snd.comp snd) (QGapTable.pairCode_primrec.comp snd).to₂))

/-- The returned code contains only dimensions and signed rational
pairs. It represents a valid strictly positive Choi matrix in the
original dimensions, with strictly less than one bit of error. -/
theorem rounded_channel {x : ChoiCode} {N : x.System} (hx : x.Presents N) :
    let y := embed (round x)
    y.1 = x.1 ∧ y.2.1 = x.2.1 ∧
    y.matrix.PosDef ∧ (∀ i j, Rational.Pair (y.matrix i j)) ∧
    ∃ K : y.System, y.Presents K ∧ |K.quantumCapacity - N.quantumCapacity| < 1 := by
  obtain ⟨hp,hr,w,⟨K,hK,hv⟩,hd⟩ := transfer
    (show Supplies x N.quantumCapacity from ⟨N,hx,rfl⟩)
  exact ⟨rfl,rfl,hp,hr,K,hK,hv.symm ▸ hd⟩

#print axioms rounded_channel
#print axioms round_primrec
#print axioms embed_primrec

end QuantumCapacity.Grid
end
