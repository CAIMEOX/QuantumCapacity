import QuantumCapacity.Computability.Coordinates
import QuantumCapacity.Computability.Expressions

/-! The sector probabilities, output basis dimensions and separating
rational threshold, including all overheads, from the raw input. -/
noncomputable section
namespace QuantumCapacity.Effective
open Signal QGap.Letter QGap.Small
open Source (Problem)
open scoped Classical
set_option synthInstance.maxSize 30000
set_option maxHeartbeats 1000000

variable {ι A : Type} [Primcodable A] {s : ι → A} {p : ι → Problem} {u v : ι → ℚ}
  {a : ι → Plan} {r : ι → ℕ}

namespace RatExpr

theorem logUpper (h : RatExpr s u) (hr : Track s r) :
    RatExpr s (fun i => Signal.logUpper (r i) (u i)) :=
  (h.inv.pow hr).exponent.rat.div hr.rat

theorem entropy (h : RatExpr s u) (hr : Track s r) :
    RatExpr s (fun i => entropyUpper (r i) (u i)) :=
  (h.mul (h.logUpper hr)).add (let k := (RatExpr.const 1).sub h; k.mul (k.logUpper hr))

theorem flag (h : RatExpr s u) : RatExpr s (fun i => flagQ (u i)) :=
  (RatExpr.const (1/2)).add ((RatExpr.const (1/16)).mul h)

theorem rate (h : RatExpr s u) : RatExpr s (fun i => rateQ (u i)) :=
  (RatExpr.const (1/3)).add (h.flag.div (.const 3))

theorem price (h : RatExpr s u) (k : RatExpr s v) :
    RatExpr s (fun i => priceQ (u i) (v i)) :=
  (((RatExpr.const (1/4)).add ((RatExpr.const (1/16*(1/2))).mul h)).add
    (((RatExpr.const (1/16*(1/3))).mul k).div (.const 2))).add
    ((RatExpr.const ((1/16)^2*(1/3)/2)).mul ((h.pow (.const 2)).add (k.pow (.const 2))))

theorem site (h : RatExpr s u) (k : RatExpr s v) (ha : Parameters s a) (hr : Track s r) :
    RatExpr s (fun i => siteApprox (a i) (r i) (u i) (v i)) := by
  have b := ha.base.pow (.const 65)
  have w := (ha.prob.pow (.const 2)).mul (((RatExpr.const 1).add (b.mul h.flag)).sub
    ((ha.gamma.pow (.const 2)).mul (k.rate.add (b.mul (h.price k)))))
  exact (w.mul (ha.prob.entropy hr)).sub (((RatExpr.const 1).sub k.rate).mul (ha.u.entropy hr))

theorem fraction (h : RatExpr s u) :
    ∃ c : ι → Fraction, Track s c ∧ ∀ i, Fraction.value (c i) = (u i:ℝ) := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc,fun i => by rw [← he]; simp [Fraction.value,RatCode.value]⟩

end RatExpr

abbrev Site (p : Problem) := Fin p.H × p.G
abbrev Private (p : Problem) :=
  (Fin p.H → QGap.Perfect.Bits p.plan.k) × QGapHash.Bits (Fin (p.plan.hash p.H))
abbrev Receive (p : Problem) := BobBasis (Fin p.H) p.G (QGap.Perfect.Bits p.plan.k)
  (QGapHash.Bits (Fin (p.plan.hash p.H)))
abbrev Leak (p : Problem) := EveBasis (Fin p.H) p.G

theorem Enum.record {I : ι → Type} [∀ i, Numbering (I i)] [∀ i, Catalogue (I i)]
    [∀ i, Fintype (I i)] (h : Enum s I) : Enum s (fun i => Public (I i)) :=
  (((Enum.fixed s Bool).prod h).arrow (Enum.fixed s Bool)).prod (h.finset.prod h.finset)

theorem Enum.packet {I L : ι → Type} [∀ i, Numbering (I i)] [∀ i, Catalogue (I i)]
    [∀ i, Fintype (I i)] [∀ i, Numbering (L i)] [∀ i, Catalogue (L i)]
    (h : Enum s I) (k : Enum s L) : Enum s (fun i => Packet (I i) (L i)) :=
  (((h.sum h).arrow (Enum.fixed s (Fin 2))).prod k).prod h.record

theorem Track.power {e k : ι → ℕ} (he : Track s e) (hk : Track s k) :
    Track s (fun i => Compiler.power (e i) (k i)) :=
  ((Track.const 2).mul he).mul hk

theorem Track.dim {e k : ι → ℕ} (he : Track s e) (hk : Track s k) :
    Track s (fun i => Compiler.dim (e i) (k i)) :=
  (Track.const 2).pow (he.power hk)

theorem Track.width {n : ι → ℕ} (h : Track s n) :
    Track s (fun i => Compiler.width (n i)) := h.mul h.succ

namespace Input

theorem shift (h : Input s p) :
    Track s (fun i => Signal.shift (Fin (p i).H) (p i).G) := (Track.const 3).mul h.SG.card

theorem sector (h : Input s p) :
    Track s (fun i => Signal.sector (Fin (p i).H) (p i).G) := (Track.const 6).mul h.SG.card

theorem fee (h : Input s p) (m : ∀ i, (p i).Hash) {x : ∀ i, (p i).Alphabet} (hx : Known s x) :
    RatExpr s (fun i => sectorWeight (p i).plan (payload (p i) (m i)) (x i)) := by
  have hr : RatExpr s (fun i => rounded (p i).plan (payload (p i) (m i)) (x i)) := by
    unfold rounded
    apply RatExpr.sum h.SG
    let U := fun i => Site (p i)
    have ht := h.up U
    exact (ht.u (fun j => m j.1) (hx.up U) (inner s U)).site
      (ht.v (fun j => m j.1) (hx.up U) (inner s U)) ht.params ((Track.const 4).mul ht.SG.card)
  exact (hr.add h.shift.rat).div h.sector.rat

theorem label (h : Input s p) : Enum s (fun i => Private (p i)) :=
  (h.S.arrow h.C).prod h.Z

theorem bob (h : Input s p) : Enum s (fun i => Receive (p i)) :=
  (h.SG.packet h.label).prod ((Enum.fixed s Bool).prod
    (Enum.fin ((Track.const 2).pow h.sector)))

theorem eve (h : Input s p) : Enum s (fun i => Leak (p i)) :=
  h.SG.packet (Enum.fixed s Unit)

theorem cut (h : Input s p) : RatExpr s (fun i => (p i).cut) := by
  have m := h.alphabet.card
  have e := h.eve.card.mul m
  have w := (h.eve.prod h.bob).card
  have c := (e.power ((Track.const 2).mul m)).add (e.power w.width)
  exact ((h.params.baseline h.H).rat.add (h.shift.add c).rat).sub
    ((h.params.gap h.H).div (.const 2))

end Input

def bases (p : Problem) : p.Bases := ⟨order _,order _,order _⟩

end QuantumCapacity.Effective
end
