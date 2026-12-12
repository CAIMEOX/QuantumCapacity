import QuantumCapacity.Source.Action
import QuantumCapacity.Entropy.Winter
import QGapLetterGap
import QGapPerfectPlan

/-! Expose the two choices of order in the alphabet. The original finite
proofs may pick arbitrary enumerations. A channel program must be able
to use its own numbering of the tables and of the slots in a packed call.
Both high and low estimates below hold for every such fixed numbering. -/
noncomputable section
namespace QuantumCapacity.Source

open QGap.Small QGap.Readback QGap.Perfect QGap.Resampling QGap.Letter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

variable {I G T V : Type} [Fintype I] [Fintype G] [Fintype T] (a : Plan)
  {H : ℕ} (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)

abbrev Tables := Table W (a.Color I)

structure Coordinates (a : Plan) (H : ℕ) (W : I → Word G) where
  rank : Tables a W ≃ Fin (Fintype.card (Tables a W))
  slot : Fin (H * a.d) ≃ Fin H × G

def indexedRep (n k : ℕ) (s : Seed) : ℚ :=
  let v := ((k:ℚ)+1)/(4*(n+1:ℚ))
  let r := if s.1 then v else v+1/4
  if s.2 then 1/2+r else 1/2-r

namespace Coordinates
variable {a W} (o : Coordinates a H W)

/-- Cancel the arbitrary bijection in `QGap.Perfect.small`. -/
def rename : Equiv.Perm (Tables a W) :=
  o.rank.trans (Fintype.equivFin _).symm

theorem rep_eq (b : Tables a W) (s : Seed) :
    rep (o.rename b) s = indexedRep (Fintype.card (Tables a W)) (o.rank b).val s := by
  simp [rename, indexedRep, rep, radius, big, small]

def packing (V : Type) : V × Fin (H*a.d) ≃ (V × Fin H) × G :=
  ((Equiv.refl V).prodCongr o.slot).trans (Equiv.prodAssoc V (Fin H) G).symm

def data (M : a.Code H) : Data (a.Alpha H W test μ) (Fin H) G
    (Bits a.k) (QGapHash.Bits (Fin (a.hash H))) where
  Xbit x i := (x.2 i).1
  Ybit x i := (x.2 i).2.1
  u x i := rep (o.rename (leftTable W (a.parse x) i)) (x.2 i).2.2.1
  v x i := rep (o.rename (rightTable W (a.parse x) i)) (x.2 i).2.2.2
  root x j := (a.parse x [] j).1
  hash b := QGapHash.applyCode M (fun i => bitRecode (b (o.slot i)))
  u_mem _ _ := rep_range _ _
  v_mem _ _ := rep_range _ _

variable [Fintype V] [DecidableEq V] [LinearOrder ((V × Fin H) × G)]
  (M : a.Code H)

local instance (priority := high) orderedEq : DecidableEq ((V × Fin H) × G) :=
  (inferInstance : LinearOrder ((V × Fin H) × G)).toDecidableEq

def taggedAction (π : Action V G) (c : V × Fin H → Aux I) :=
  fun r i => o.rename (semantic W (copies H π) c a.k r i)

def experiment (π : Action V G) (c : V × Fin H → Aux I) :=
  QGap.Perfect.experiment a.levels (edges (copies H π)) (o.taggedAction π c)

variable (π : Action V G) (c : V × Fin H → Aux I)
  (hc : Good a.levels W (copies H π) a.k test μ c)

include hc in
lemma realized : (o.data test μ M).Realizes (o.experiment π c)
    (a.encode W test μ π c hc) := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro w v i g
    exact congrArg (fun b => rep (o.rename b) (w.2.2 ((v,i),g)))
      (trim_left W (labels (copies H π) c w) (fun j => (v,j)) i g).symm
  intro w v i g
  let j := (edges (copies H π)).symm ((v,i),g)
  have ht := matching_tables W (copies H π) c w.1 j
  rw [show edges (copies H π) j = _ from Equiv.apply_symm_apply _ _] at ht
  exact congrArg (fun b => rep (o.rename b) (w.2.2 j))
    (ht.trans (trim_right W (labels (copies H π) c w) (fun t => (v,t)) i g).symm)

include hc in
lemma honest_message (w : Inputs (V × Fin H) G a.k) :
    (o.data test μ M).message (a.encode W test μ π c hc w) =
      withRoot (hashAll (o.packing V) M) w := by
  refine Prod.ext ?_ rfl
  funext i
  exact congrArg Prod.fst (trim_root W (labels (copies H π) c w) i)

omit [LinearOrder ((V × Fin H) × G)] in
lemma decodes (P : Law (V → a.Alpha H W test μ)) (x : V → a.Alpha H W test μ) :
    let e := (o.data test μ M).experiment a P
    Decodes W (a.fullPaint W test μ x) (e.u x) (e.v x) := by
  intro e i j h
  apply o.rename.injective
  exact rep_decode (s := ((x i.1.1).2 (i.1.2,i.2)).2.2.1)
    (r := ((x j.1.1).2 (j.1.2,j.2)).2.2.2) h

omit [LinearOrder ((V × Fin H) × G)] in
lemma spacing (P : Law (V → a.Alpha H W test μ)) (hf : a.Fits W)
    (x : V → a.Alpha H W test μ) (i j : (V × Fin H) × G) :
    let e := (o.data test μ M).experiment a P
    e.u x i ≠ e.v x j → (a.Δ:ℝ) ≤ |(e.u x i:ℝ) - (e.v x j:ℝ)| :=
  hf.2.2.2 (o.rename (leftTable W (a.fullPaint W test μ x) i))
    (o.rename (rightTable W (a.fullPaint W test μ x) j))
    ((x i.1.1).2 (i.1.2,i.2)).2.2.1 ((x j.1.1).2 (j.1.2,j.2)).2.2.2

end Coordinates
end QuantumCapacity.Source
end
