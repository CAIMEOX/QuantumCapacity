import QuantumCapacity.Computability.Prices

/-! Algebraic expressions for vacuum, the pure left signal and the noisy
right signal, with activity masks on the two different tensor halves. -/
noncomputable section
namespace QuantumCapacity.Effective
open QGap.Letter QGap.Small QGap.Activity QGapSignals
open scoped Classical

variable {ι A : Type} [Primcodable A] {s : ι → A} {a : ι → Plan}
  {r c : ι → Fin 2} {t u : ι → ℝ} {b : ι → Bool}
  {I : ι → Type} [∀ i, Numbering (I i)] [∀ i, Catalogue (I i)] [∀ i, Fintype (I i)]

omit [∀ i, Catalogue (I i)] [∀ i, Fintype (I i)] in
theorem Known.inl {J : ι → Type} [∀ i, Numbering (J i)] {j : ∀ i, I i} (h : Known s j) :
    Known s (fun i => (Sum.inl (j i) : I i ⊕ J i)) := (Track.const 0).pack h.code

omit [∀ i, Catalogue (I i)] [∀ i, Fintype (I i)] in
theorem Known.inr {J : ι → Type} [∀ i, Numbering (J i)] {j : ∀ i, I i} (h : Known s j) :
    Known s (fun i => (Sum.inr (j i) : J i ⊕ I i)) := (Track.const 1).pack h.code

theorem Enum.full (e : Enum s I) : Known s (fun i => (Finset.univ : Finset (I i))) := by
  have h : Known s (fun i (_ : I i) => true) := e.pi (.fixed true)
  have he : Known s (fun i (x : I i) => decide (x ∈ (Finset.univ : Finset (I i)))) :=
    h.congr fun i => by funext; simp
  exact he.code

omit [∀ i, Fintype (I i)] in
theorem Enum.empty (e : Enum s I) : Known s (fun i => (∅ : Finset (I i))) := by
  have h : Known s (fun i (_ : I i) => false) := e.pi (.fixed false)
  have he : Known s (fun i (x : I i) => decide (x ∈ (∅ : Finset (I i)))) :=
    h.congr fun i => by funext; simp
  exact he.code

namespace RExpr
theorem spin (h : Known s b) : RExpr s (fun i => QGapNoise.spin (b i)) :=
  ite h.bool.isTrue one one.neg
theorem vac (hr : Known s r) (hc : Known s c) : RExpr s (fun i => QGap.Activity.vac (r i) (c i)) :=
  ite ((hr.eq (.fixed 0)).and (hc.eq (.fixed 0))) one zero

theorem ket (ht : RExpr s t) (hu : RExpr s u) (hr : Known s r) :
    RExpr s (fun i => QGapSignals.ket (t i) (u i) (r i)) :=
  ite (hr.eq (.fixed 0)) (one.sub ht).sqrt (hu.mul ht.sqrt)

theorem pure (ht : RExpr s t) (hb : Known s b) (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => pureQ (t i) (b i) (r i) (c i)) :=
  ((ht.ket (spin hb) hr).mul (ht.ket (spin hb) hc)).complex

theorem mixed (ht : RExpr s t) (hu : RExpr s u) (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => mixedQ (t i) (u i) (r i) (c i)) :=
  ((((one.add hu).div two).mul ((ht.ket one hr).mul (ht.ket one hc))).add
    (((one.sub hu).div two).mul ((ht.ket one.neg hr).mul (ht.ket one.neg hc)))).complex

end RExpr

namespace Parameters
theorem realGamma (h : Parameters s a) : RExpr s (fun i => γ (a i).x) :=
  (RExpr.rat h.gamma).congr fun _ => by simp [γ, Plan.x]

theorem leftSite (h : Parameters s a) {P : ι → Prop} [DecidablePred P] (hp : Decides s P)
    (hb : Known s b) (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => oneSite (a i) (if P i then some (false,b i) else none) (r i) (c i)) :=
  (Written.ite hp ((RExpr.rat h.prob).pure hb hr hc) (RExpr.vac hr hc).complex).congr
    fun i => by by_cases hi : P i <;> simp [hi,oneSite]

theorem rightSite (h : Parameters s a) {P : ι → Prop} [DecidablePred P] (hp : Decides s P)
    (hb : Known s b) (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => oneSite (a i) (if P i then some (true,b i) else none) (r i) (c i)) :=
  (Written.ite hp ((RExpr.rat h.u).mixed (h.realGamma.mul (RExpr.spin hb)) hr hc)
    (RExpr.vac hr hc).complex).congr fun i => by by_cases hi : P i <;> simp [hi,oneSite]

variable [∀ i, DecidableEq (I i)] {x y : ∀ i, I i → Bool}
  {R C : ∀ i, Reg (I i)} {S T : ∀ i, Finset (I i)}

theorem weak (h : Parameters s a) (e : Enum s I) (hx : Known s x) (hy : Known s y)
    (hs : Known s S) (ht : Known s T) (hr : Known s R) (hc : Known s C) :
    CExpr s (fun i => QGap.Letter.weak (a i) (x i) (y i) (S i) (T i) (R i) (C i)) := by
  let f := fun i j => oneSite (a i) (sites (x i) (y i) (S i) (T i) j) (R i j) (C i j)
  have u := inner s I
  have ei := e.up I
  have ep := ei.sum ei
  have hl : CExpr s (fun i => ∏ j, f i (Sum.inl j)) := by
    apply CExpr.prod e
    exact (h.up I).leftSite ((hs.up I).member ei u) ((hx.up I).app ei u)
      ((hr.up I).app ep u.inl) ((hc.up I).app ep u.inl)
  have hv : CExpr s (fun i => ∏ j, f i (Sum.inr j)) := by
    apply CExpr.prod e
    exact (h.up I).rightSite ((ht.up I).member ei u) ((hy.up I).app ei u)
      ((hr.up I).app ep u.inr) ((hc.up I).app ep u.inr)
  exact (hl.mul hv).congr fun i => (Fintype.prod_sum_type (f i)).symm

theorem selected (h : Parameters s a) (e : Enum s I) (bob : Bool)
    (hx : Known s x) (hy : Known s y) {z : ∀ i, Public (I i)} (hz : Known s z)
    (hr : Known s R) (hc : Known s C) :
    CExpr s (fun i => QGap.Letter.selected (a i) bob (x i) (y i) (z i) (R i) (C i)) :=
  h.weak e hx hy ((Decides.const (bob = true)).choose e.empty hz.snd.snd)
    ((Decides.const (bob = true)).choose e.full hz.snd.fst) hr hc

end Parameters
end QuantumCapacity.Effective
end
