import QuantumCapacity.Computability.Prefixes
import QGapPerfectPlan

/-! Effective packing parameters. Table spacing is computed after the
identifier length, before evaluating the dyadic and hashing parameters. -/
namespace QuantumCapacity.Effective
open QGap.Small QGap.Perfect QGap.Readback
open scoped Classical
set_option maxHeartbeats 600000

variable {ι κ A B : Type} [Primcodable A] [Primcodable B]
  {s : ι → A} {t : κ → B} {a : ι → Plan} {H : ι → ℕ}
  {I G : ι → Type} [∀ i, Numbering (I i)] [∀ i, Catalogue (I i)] [∀ i, Fintype (I i)]
  [∀ i, Numbering (G i)] [∀ i, Catalogue (G i)] [∀ i, Fintype (G i)]

structure Parameters (s : ι → A) (a : ι → Plan) : Prop where
  d : Track s (fun i => (a i).d)
  L : Track s (fun i => (a i).L)
  W : Track s (fun i => (a i).W)
  g : RatExpr s (fun i => (a i).g)
  delta : RatExpr s (fun i => (a i).Δ)

theorem RatExpr.exponent {x : ι → ℚ} (h : RatExpr s x) :
    Track s (fun i => QGap.Small.exponent (x i)) := h.ceil.log2.succ

theorem Track.bits {k : ι → ℕ} (hk : Track s k) : Enum s (fun i => Bits (k i)) :=
  (Enum.fin hk).arrow (Enum.fixed s Bool)

theorem Enum.aux (h : Enum s I) : Enum s (fun i => Aux (I i)) :=
  Enum.fin ((Track.const 2).mul h.card).succ

theorem Vocab.plan [∀ i, Nonempty (G i)]
    {W : ∀ i, I i → Word (G i)} (h : Vocab s W) {x : ι → ℚ}
    (hx : RatExpr s x) (hp : ∀ i, 0 < x i) :
    Parameters s (fun i => Plan.fromWords (W i) (x i) (hp i)) := by
  have hk : Track s (fun i => bits (Fintype.card (I i)) (x i)) :=
    (((RatExpr.const 8).mul h.indices.card.rat).div hx).exponent
  have hc := (h.tables (hk.bits.prod h.indices.aux)).card
  have ht : Track s (fun i => tableCount (W i) (bits (Fintype.card (I i)) (x i))) :=
    hc.congr fun _ => count_tables _ _
  refine ⟨h.gens.card, h.indices.card, ?_, hx, ?_⟩
  · exact h.indices.addUp (f := fun i j => (W i j).length) h.word.list_length
  · exact (RatExpr.const 1).div ((RatExpr.const 4).mul (ht.rat.add (.const 1)))

namespace Parameters

theorem pull (h : Parameters s a) {u : κ → ι} (hu : Track t (fun i => s (u i))) :
    Parameters t (fun i => a (u i)) :=
  ⟨h.d.pull hu,h.L.pull hu,h.W.pull hu,h.g.pull hu,h.delta.pull hu⟩

theorem up (h : Parameters s a) (U : ι → Type) [∀ i, Numbering (U i)] :
    Parameters (extend s U) (fun z => a z.1) := h.pull (u := Sigma.fst) (outer s U)

theorem k (h : Parameters s a) : Track s (fun i => (a i).k) :=
  (((RatExpr.const 8).mul h.L.rat).div h.g).exponent

theorem colors (h : Parameters s a) (e : Enum s I) :
    Enum s (fun i => (a i).Color (I i)) := h.k.bits.prod e.aux

theorem theta (h : Parameters s a) : RatExpr s (fun i => (a i).θ) :=
  (RatExpr.const 1).div ((RatExpr.const 2).add
    ((((RatExpr.const 16).mul h.d.rat).mul h.W.rat).div
      (h.g.mul ((RatExpr.const ((1/16)^2*(1/3))).mul (h.delta.pow (.const 2))))))

theorem j (h : Parameters s a) : Track s (fun i => (a i).j) :=
  (Track.const 2).mul ((Track.const 32).max
    (((RatExpr.const 512).div h.theta).exponent.max
      ((((RatExpr.const 24).mul h.L.rat).mul h.d.rat).div h.g).exponent))

theorem base (h : Parameters s a) : RatExpr s (fun i => (a i).base) :=
  (RatExpr.const 1).div ((RatExpr.const 2).pow h.j)

theorem gamma (h : Parameters s a) : RatExpr s (fun i => (a i).base^32) :=
  h.base.pow (.const 32)

theorem u (h : Parameters s a) : RatExpr s (fun i => (a i).u) := h.gamma.pow (.const 12)

theorem length (h : Parameters s a) : Track s (fun i => (a i).length) :=
  (Track.const 2).add (((RatExpr.const 160).div
    (h.theta.mul (((RatExpr.const (1/2)).pow h.j).pow (.const 65)))).ceil)

theorem prob (h : Parameters s a) : RatExpr s (fun i => (a i).t) := h.u.pow h.length

theorem width (h : Parameters s a) : Track s (fun i => (a i).width) :=
  ((h.j.mul (.const 32)).mul (.const 12)).mul h.length

theorem lower (h : Parameters s a) : RatExpr s (fun i => (a i).lower) :=
  (h.theta.mul ((h.prob.pow (.const 2)).mul (h.width.rat.mul h.prob))).mul
    (h.base.pow (.const 129))

theorem packing (h : Parameters s a) : Track s (fun i => (a i).packing) :=
  (((RatExpr.const 64).div h.lower).add
    (((RatExpr.const 4).mul (((RatExpr.const 128).div h.lower).pow (.const 2))).div
      (h.gamma.pow (.const 6)))).ceil.succ

theorem hash (h : Parameters s a) (hh : Track s H) :
    Track s (fun i => (a i).hash (H i)) :=
  (((RatExpr.const 1).sub (h.gamma.pow (.const 6))).mul (hh.rat.mul h.d.rat)).floor

theorem hashBits (h : Parameters s a) (hh : Track s H) :
    Enum s (fun i => QGapHash.Bits (Fin ((a i).hash (H i)))) :=
  (Enum.fin (h.hash hh)).arrow (Enum.fixed s QGapHash.Bit)

theorem codes (h : Parameters s a) (hh : Track s H) :
    Enum s (fun i => (a i).Code (H i)) :=
  (Enum.fin (hh.mul h.d)).arrow (h.hashBits hh)

theorem baseline (h : Parameters s a) (hh : Track s H) :
    Track s (fun i => (a i).baseline (H i)) := (hh.mul h.k).add (h.hash hh)

theorem gap (h : Parameters s a) (hh : Track s H) :
    RatExpr s (fun i => (a i).rationalGap (H i)) := h.lower.mul (hh.rat.mul h.d.rat)

end Parameters
end QuantumCapacity.Effective
