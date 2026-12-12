import QuantumCapacity.Computability.HashSignal
import QuantumCapacity.Computability.Alphabet

/-! A uniform *single* hash search. The strict energy inequality reduces
to a finite calculation with rational pairs. Existence of a good hash is
used to verify the first returned name, never as data for the program. -/
noncomputable section
namespace QuantumCapacity.Effective
open QGap.Small QGapHash
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 12000

variable {ι A : Type} [Primcodable A] {s : ι → A} {a : ι → Plan}
  {I J : ι → Type} [∀ i, Numbering (I i)] [∀ i, Catalogue (I i)]
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Numbering (J i)] [∀ i, Catalogue (J i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {P Q X : ∀ i, Bits (I i)} {M : ∀ i, Code (I i) (J i)} {Z : ∀ i, Bits (J i)}

omit [∀ i, DecidableEq (I i)] in
theorem Enum.massReal {d : ι → ℚ} (e : Enum s I) : Radical s d (fun i => mass (I i)) :=
  (Radical.rat e.card.rat.inv).congr (by simp [mass])

namespace Parameters

omit [∀ i, DecidableEq (I i)] in
theorem weightReal (e : Enum s I) (f : Enum s J)
    (hm : Known s M) (hz : Known s Z) (hx : Known s X) :
    Radical s (hashRad a) (fun i => weight (M i) (Z i) (X i)) :=
  (Radical.ite ((hm.applyCode hx e f).eq hz) .one .zero).sub f.bits.massReal

theorem deltaReal (h : Parameters s a) (e : Enum s I) (f : Enum s J)
    (hm : Known s M) (hz : Known s Z) (hp : Known s P) (hq : Known s Q) :
    Radical s (hashRad a) (fun i => QGapHash.delta (a i).u (γ (a i).x) (M i) (Z i) (P i) (Q i)) := by
  let U := fun i => Bits (I i)
  have hx := inner s U
  have hw := weightReal (a := fun z : Σ i, U i => a z.1)
    (e.up U) (f.up U) (hm.up U) (hz.up U) hx
  have hs := (h.up U).stateReal (e.up U) hx (hp.up U) (hq.up U)
  have ht : Radical s (hashRad a) (fun i => ∑ x, weight (M i) (Z i) x *
      state (a i).u (γ (a i).x) x (P i) (Q i)) := by
    apply Radical.sum e.bits
    exact hw.mul hs (h.up U).hashRoot
  refine (ht.mul e.bits.massReal h.hashRoot).congr fun i => ?_
  rw [centered,Fintype.expect_eq_sum_div_card,div_eq_mul_inv]
  rfl

theorem energyReal (h : Parameters s a) (e : Enum s I) (f : Enum s J)
    (hm : Known s M) (hz : Known s Z) :
    Radical s (hashRad a) (fun i => energy (a i).u (γ (a i).x) (M i) (Z i)) := by
  let U := fun i => Bits (I i)
  let V := fun z : Σ i, U i => U z.1
  have hp := (inner s U).up V
  have hq := inner (extend s U) V
  have hi := (e.up U).up V
  have ha := (h.up U).up V
  have hd := ha.hashRoot
  have hx := ha.deltaReal hi ((f.up U).up V) ((hm.up U).up V) ((hz.up U).up V) hp hq
  have hr := (ha.invRoot hi hp).mul (ha.invRoot hi hq) hd
  unfold energy
  apply Radical.sum e.bits
  apply Radical.sum (e.bits.up U)
  exact ((hx.sq hd).mul hr hd).congr fun i => by rw [div_eq_mul_inv,mul_inv]

theorem certificateReal (h : Parameters s a) (e : Enum s I) (f : Enum s J)
    (hm : Known s M) :
    Radical s (hashRad a) (fun i => certificate (a i).u (γ (a i).x) (M i)) := by
  let U := fun i => Bits (J i)
  have ht : Radical s (hashRad a) (fun i => ∑ z, energy (a i).u (γ (a i).x) (M i) z) := by
    apply Radical.sum f.bits
    exact (h.up U).energyReal (e.up U) (f.up U) (hm.up U) (inner s U)
  exact (Radical.nat f.bits.card).mul ht h.hashRoot

omit [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] in
theorem squaredBound (h : Parameters s a) (e : Enum s I) (f : Enum s J) :
    Radical s (hashRad a) (fun i => (bound (I i) (J i) (a i).u (γ (a i).x))^2) := by
  have hd := h.hashRoot
  have hb : Radical s (hashRad a) (fun i => b0 (a i).u (γ (a i).x)) :=
    Radical.one.add ((Radical.two.mul (h.gammaReal.sq hd) hd).mul h.rootRad hd)
  have hr := ((RatExpr.const 2).pow f.card).div ((RatExpr.const 2).pow e.card)
  refine ((Radical.rat hr).mul (hb.pow e.card hd) hd).congr fun i => ?_
  simp only [bound,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  rw [Real.sq_sqrt (by unfold b0; positivity)]

theorem hashOK (h : Parameters s a) {H : ι → ℕ} (hh : Track s H)
    {m : ∀ i, (a i).Code (H i)} (hm : Known s m) :
    Decides s (fun i => (a i).HashOK (m i)) := by
  have e := Enum.fin (hh.mul h.d)
  have f := Enum.fin (h.hash hh)
  exact ((h.certificateReal e f hm).lt (h.squaredBound e f) h.hashRoot).congr
    (fun i => ((a i).search_test (m i)).symm)

end Parameters

theorem Input.chooseHash {p : ι → Source.Problem} (h : Input s p) :
    ∃ m : ∀ i, (p i).Hash, Known s m ∧ ∀ i, (p i).plan.HashOK (m i) := by
  refine h.hashes.find (P := fun i m => (p i).plan.HashOK m) ?_
    (fun i => (p i).plan.fixed_code le_rfl)
  exact (h.params.up _).hashOK (h.H.up _) (inner s _)

#print axioms Input.chooseHash
end QuantumCapacity.Effective
end
