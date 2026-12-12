import QuantumCapacity.Computability.Qubits

/-! Serialization of actual signal states. Both matrices include the
public record. Bob alone carries the root label, hash and charged sector. -/
noncomputable section
namespace QuantumCapacity.Effective
open QGap.Small QGap.Letter QGap.FlagBridge
open QGap.Resampling (Flags)
open Source (Problem)
open scoped Classical
set_option synthInstance.maxSize 30000
set_option maxHeartbeats 1200000

variable {ι A : Type} [Primcodable A] {s : ι → A} {a : ι → Plan}
  {I : ι → Type} [∀ i, Numbering (I i)] [∀ i, Catalogue (I i)]
  {F : ∀ i, Flags (I i)} {j : ∀ i, I i}

theorem RExpr.coin {v : ι → ℝ} {b : ι → Bool} (h : RExpr s v) (hb : Known s b) :
    RExpr s (fun i => QGap.Resampling.coin (v i) (b i)) :=
  ite hb.bool.isTrue h (one.sub h)

theorem Enum.rate (e : Enum s I) (hf : Known s F) (hj : Known s j) :
    RExpr s (fun i => rateOf (F i) (j i)) := by
  have hb := hf.app ((Enum.fixed s Bool).prod e) ((Known.fixed true).pair hj)
  have h3 : RExpr s (fun _ => 3) := (RExpr.rat (.const 3)).congr (by simp)
  exact RExpr.ite hb.bool.isTrue (RExpr.two.div h3) (RExpr.one.div h3)

theorem Parameters.activity (h : Parameters s a) (e : Enum s I)
    (hf : Known s F) (hj : Known s j) :
    RExpr s (fun i => active (a i) (F i) (j i)) := by
  have hb := hf.app ((Enum.fixed s Bool).prod e) ((Known.fixed false).pair hj)
  have hw := RExpr.ite hb.bool.isTrue .one .zero
  have ht := (RExpr.rat h.prob).pow (.const 2)
  exact ht.mul (RExpr.one.add (((RExpr.rat h.base).pow (.const 65)).mul hw))

theorem Enum.masks [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (e : Enum s I) (h : Parameters s a) {z : ∀ i, Public (I i)} (hz : Known s z) :
    RExpr s (fun i => QGap.Letter.masks (a i) (z i).1 (z i).2.1 (z i).2.2) := by
  have v := inner s I
  have ei := e.up I
  have hr := ei.rate (hz.fst.up I) v
  have ha := (h.up I).activity ei (hz.fst.up I) v
  unfold QGap.Letter.masks QGapMasks.wt
  apply RExpr.mul
  · apply RExpr.prod e
    exact RExpr.ite ((hz.snd.fst.up I).member ei v) hr (RExpr.one.sub hr)
  · apply RExpr.prod e
    exact RExpr.ite ((hz.snd.snd.up I).member ei v) ha (RExpr.one.sub ha)

theorem RExpr.register {M : ι → ℕ} (hM : Track s M) {v : ι → ℚ} (hv : RatExpr s v)
    {r c : ∀ i, Bool × QGapFee.Fine (M i)} (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => QGapFee.register (M i) (v i) (r i) (c i)) := by
  have ht := RExpr.ite hr.fst.bool.isTrue ((RExpr.two.pow hM).inv)
    (RExpr.ite (hr.snd.fin.eq (.const 0)) .one .zero)
  have hu := (RExpr.rat hv).coin hr.fst
  refine (Written.ite (hr.eq hc) (hu.mul ht).complex CExpr.zero).congr ?_
  intro i
  rw [QGapFee.register,Matrix.diagonal_apply]
  rfl

namespace Input

variable {p : ι → Problem} {x : ∀ i, (p i).Alphabet} {m : ∀ i, (p i).Hash}

theorem recordProb (h : Input s p) (m : ∀ i, (p i).Hash) (hx : Known s x)
    {z : ∀ i, Public (Site (p i))} (hz : Known s z) :
    RExpr s (fun i => publicProb (p i).plan ((payload (p i) (m i)).u (x i))
      ((payload (p i) (m i)).v (x i)) (z i)) := by
  let U := fun i => Bool × Site (p i)
  have e := (Enum.fixed s Bool).prod h.SG
  have k := inner s U
  have hf := (hz.fst.up U).app (e.up U) k
  have hu := (h.up U).u (fun z => m z.1) (hx.up U) k.snd
  have hv := (h.up U).v (fun z => m z.1) (hx.up U) k.snd
  have hp := RExpr.rat (RatExpr.flag (Written.ite k.fst.bool.isTrue hv hu))
  unfold publicProb
  refine RExpr.mul ?_ (h.SG.masks h.params hz)
  unfold QGap.Resampling.pmass
  apply RExpr.prod e
  exact (hp.coin hf).congr (fun i => by rw [Signal.cast_flag]; rfl)

theorem signal (h : Input s p) (m : ∀ i, (p i).Hash) (hx : Known s x)
    {L : ι → Type} [∀ i, Numbering (L i)] [∀ i, DecidableEq (L i)] (bob : Bool)
    {Y : ∀ i, (p i).Alphabet → L i} (hy : Known s (fun i => Y i (x i)))
    {r c : ∀ i, Packet (Site (p i)) (L i)} (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => (payload (p i) (m i)).signal (p i).plan bob (Y i) (x i) (r i) (c i)) := by
  let U := fun i => Site (p i)
  have hl : Known s (fun i => (payload (p i) (m i)).Xbit (x i)) :=
    h.SG.pi ((h.up U).Xbit (fun z => m z.1) (hx.up U) (inner s U))
  have ht : Known s (fun i => (payload (p i) (m i)).Ybit (x i)) :=
    h.SG.pi ((h.up U).Ybit (fun z => m z.1) (hx.up U) (inner s U))
  have hw := h.params.selected h.SG bob hl ht hr.snd hr.fst.fst hc.fst.fst
  have hp := (h.recordProb m hx hr.snd).complex
  have htag := Written.ite (hr.fst.snd.eq hc.fst.snd)
    (Written.ite (hy.eq hr.fst.snd) hw CExpr.zero) CExpr.zero
  refine (Written.ite (hr.snd.eq hc.snd) (hp.mul htag) CExpr.zero).congr fun i => ?_
  simp only [Data.signal,bundle,tag,Matrix.blockDiagonal_apply,Matrix.smul_apply,
    smul_eq_mul]
  split_ifs <;> rfl

theorem leak (h : Input s p) (m : ∀ i, (p i).Hash) (hx : Known s x)
    {r c : ∀ i, Leak (p i)} (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => (payload (p i) (m i)).zeta (p i).plan (x i) (r i) (c i)) :=
  h.signal m hx false (Y := fun _ _ => ()) (.fixed ()) hr hc

theorem receive (h : Input s p) (hm : Known s m) (hx : Known s x)
    {r c : ∀ i, Receive (p i)} (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => Signal.receiver (p i).plan (payload (p i) (m i)) (x i) (r i) (c i)) := by
  have hl := (h.roots m hx).pair (h.hashValue hm hx)
  have hu := h.signal m hx true (Y := fun i => (payload (p i) (m i)).label) hl hr.fst hc.fst
  have ht := RExpr.register h.sector (h.fee m hx) hr.snd hc.snd
  exact hu.mul ht

end Input
end QuantumCapacity.Effective
end
