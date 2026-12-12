import QuantumCapacity.Blocks.Decision
import QuantumCapacity.RationalGap

/-! No effective input-dependent cutoff. The proposed cutoff program
may inspect the entire rational table and need halt only on the promised
positive definite channels. All joint vectors at every length through
the proposed cutoff may be reselected. -/
noncomputable section
namespace QuantumCapacity
open QGapCompiler HaltingGameValue Nat.Partrec
open scoped Classical ComplexOrder

namespace Blocks

def below (r : Fraction) : Fraction := (r.1, r.2.1 + (r.2.2+1), r.2.2)

theorem below_value (r : Fraction) : (below r).value = r.value - 1 := by
  simp only [below,Fraction.value,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem below_primrec : Primrec below :=
  Primrec.fst.pair ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.snd))

theorem rate_eq {x : ChoiCode} {N : x.System} (hx : x.Presents N) (n : ℕ) :
    a x.matrix n = (N.tensorPower n).coherentInformation := by
  rw [← hx.2,Operational.block_eq]

theorem seen_sound {x : ChoiCode} {N : x.System} (hx : x.Presents N)
    {r : Fraction} {b : ℕ} (h : Seen x r b) : r.value < N.quantumCapacity := by
  obtain ⟨j,hj⟩ := h
  have he := pass_sound (hx.2 ▸ channel_of_qit N : Channel x.matrix) (Nat.succ_pos j.val) hj
  rw [rate_eq hx] at he
  exact he.trans_le ((capacity_le_iff_blocks N _).mp le_rfl _ (Nat.succ_pos _))

theorem unseen_bound {x : ChoiCode} {N : x.System} (hx : x.Presents N)
    {r : Fraction} {b : ℕ} (h : ¬ Seen x (below r) b) {n : ℕ} (hn : 0 < n) (hb : n ≤ b) :
    (N.tensorPower n).coherentInformation / n ≤ r.value := by
  rw [← rate_eq hx]
  by_contra! hh
  have hu := pass_of_large (hx.2 ▸ channel_of_qit N : Channel x.matrix) (below r) hn
    (by rw [below_value, sub_add_cancel]; exact hh)
  apply h
  exact ⟨⟨n-1,by omega⟩, by simpa only [Nat.sub_add_cancel hn] using hu⟩

/-- A decidable test with no false positives cannot accept every
halting program, even with an input-dependent time budget. -/
theorem missed {P : Code → Prop} (hp : ComputablePred P)
    (hs : ∀ c, P c → HaltsOnEmptyInput c) :
    ∃ c, HaltsOnEmptyInput c ∧ ¬ P c := by
  by_contra! h
  exact MIPRE.halting_undecidable (hp.of_eq fun c => ⟨hs c,h c⟩)

end Blocks

open Blocks

/-- Every proposed halting-on-promise cutoff misses by more than one
qubit per use at *every* length up to and including one past its answer. -/
theorem no_block_cutoff {b : Grid.RationalCode →. ℕ} (hb : Partrec b)
    (ht : ∀ (x : Grid.RationalCode) (N : (Grid.embed x).System), (Grid.embed x).Presents N →
      (Grid.embed x).matrix.PosDef → (b x).Dom) :
    ∃ (x : Grid.RationalCode) (N : (Grid.embed x).System),
      (Grid.embed x).Presents N ∧ (Grid.embed x).matrix.PosDef ∧
      ∃ k ∈ b x, ∀ n : ℕ, 0 < n → n ≤ k + 1 →
        (N.tensorPower n).coherentInformation / n + 1 < N.quantumCapacity := by
  obtain ⟨f,hf,he⟩ := positive_rational_reduction
  choose N hn hp hl using fun c => (he c).2.2
  have hd (c : Code) := ht (f c).1 (N c) (hn c) (he c).1
  let k := fun c => (b (f c).1).get (hd c)
  have hk (c : Code) : k c ∈ b (f c).1 := Part.get_mem (hd c)
  have hcomp : Computable k := (hb.comp (Computable.fst.comp hf)).of_eq_tot hk
  let P := fun c => Seen (Grid.embed (f c).1) (below (f c).2) (k c + 1)
  have hP : ComputablePred P := by
    have hm := (Grid.embed_primrec.to_comp.comp (Computable.fst.comp hf)).pair
      ((below_primrec.to_comp.comp (Computable.snd.comp hf)).pair
        (Primrec.succ.to_comp.comp hcomp))
    exact (seen_primrec.decide.to_comp.comp hm).computablePred
  have hs (c : Code) (h : P c) : HaltsOnEmptyInput c := by
    have hu := seen_sound (hn c) h
    rw [below_value] at hu
    by_contra hh
    linarith only [hu,hl c hh]
  obtain ⟨c,hc,hm⟩ := missed hP hs
  refine ⟨(f c).1,N c,hn c,(he c).1,k c,hk c,fun n hpos hb' => ?_⟩
  exact (add_le_add_left (unseen_bound (hn c) hm hpos hb') 1).trans_lt (hp c hc)

/-- In particular there is no total computable bound depending on the
input table. The finite maximum can freely choose all of its witnesses. -/
theorem late_blocks (b : Grid.RationalCode → ℕ) (hb : Computable b) :
    ∃ (x : Grid.RationalCode) (N : (Grid.embed x).System),
      (Grid.embed x).Presents N ∧ (Grid.embed x).matrix.PosDef ∧
      ∀ n : ℕ, 0 < n → n ≤ b x →
        (N.tensorPower n).coherentInformation / n + 1 < N.quantumCapacity := by
  obtain ⟨x,N,hx,hp,k,hk,h⟩ := no_block_cutoff hb (fun _ _ _ _ => trivial)
  have he : k = b x := Part.mem_some_iff.mp hk
  exact ⟨x,N,hx,hp,fun n hn hl => h n hn (by omega)⟩

#print axioms no_block_cutoff
#print axioms late_blocks
end QuantumCapacity
end
