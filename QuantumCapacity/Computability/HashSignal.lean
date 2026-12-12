import QuantumCapacity.Computability.Quadratic
import QuantumCapacity.Computability.Parameters
import QuantumCapacity.Computability.Binary

/-! Every entry used by the hash certificate is in the same quadratic
extension. Its radicand is 1-u. The identity u = γ^12 makes √u rational. -/
noncomputable section
namespace QuantumCapacity.Effective
open QGap.Small QGapHash
open scoped Classical
set_option maxHeartbeats 500000
variable {ι A : Type} [Primcodable A] {s : ι → A} {a : ι → Plan}
  {p q x : ι → Bit}

abbrev hashRad (a : ι → Plan) := fun i => 1 - (a i).u

namespace Parameters

theorem hashRoot (h : Parameters s a) : Root s (hashRad a) := by
  refine ⟨(RatExpr.const 1).sub h.u,fun i => sub_nonneg.mpr ?_⟩
  have hu : ((a i).u:ℝ) < 1 := (a i).pair.2.2.2.1.trans (by norm_num)
  exact_mod_cast hu.le

theorem gammaReal (h : Parameters s a) :
    Radical s (hashRad a) (fun i => γ (a i).x) :=
  (Radical.rat h.gamma).congr fun _ => by simp [γ,Plan.x]

theorem rootU (h : Parameters s a) :
    Radical s (hashRad a) (fun i => Real.sqrt ((a i).u:ℝ)) := by
  refine (Radical.rat (h.gamma.pow (.const 6))).congr fun i => ?_
  rw [(a i).u_eq,show (12:ℕ) = 6 * 2 by rfl,pow_mul,Real.sqrt_sq (by positivity)]
  simp [γ,Plan.x]

theorem rootRad (h : Parameters s a) :
    Radical s (hashRad a) (fun i => Real.sqrt ((a i).u * (1-(a i).u:ℝ))) := by
  refine (h.rootU.mul Radical.sqrt h.hashRoot).congr fun i => ?_
  have hp := (a i).pair.2.1.trans (a i).pair.2.2.1
  simp [Real.sqrt_mul hp.le,hashRad]

theorem probRat (h : Parameters s a) (hp : Known s p) :
    ∃ r, RatExpr s r ∧ ∀ i, (r i:ℝ) = QGapHash.prob (a i).u (p i) := by
  refine ⟨_,Written.ite (hp.eq (.fixed 0)) h.hashRoot.rat h.u,fun i => ?_⟩
  by_cases hi : p i = 0 <;> simp [hashRad,QGapHash.prob,hi]

theorem rhoReal (h : Parameters s a) (hx : Known s x) (hp : Known s p) (hq : Known s q) :
    Radical s (hashRad a) (fun i => rho (a i).u (γ (a i).x) (x i) (p i) (q i)) := by
  obtain ⟨r,hr,he⟩ := h.probRat hp
  have hx' : Radical s (hashRad a) (fun i => polarity (x i)) :=
    Radical.ite (hx.eq (.fixed 0)) .one (Radical.one.neg)
  exact Radical.ite (hp.eq hq) ((Radical.rat hr).congr he)
    ((h.gammaReal.mul hx' h.hashRoot).mul h.rootRad h.hashRoot)

theorem invSqrt (h : Parameters s a) (hp : Known s p) :
    Radical s (hashRad a) (fun i => (Real.sqrt (QGapHash.prob (a i).u (p i)))⁻¹) := by
  obtain ⟨r,hr,he⟩ := h.probRat hp
  have hs : Radical s (hashRad a) (fun i => Real.sqrt (QGapHash.prob (a i).u (p i))) := by
    refine (Radical.ite (hp.eq (.fixed 0)) Radical.sqrt h.rootU).congr fun i => ?_
    by_cases hi : p i = 0 <;> simp [QGapHash.prob,hi,hashRad]
  refine (hs.mul (Radical.rat hr.inv) h.hashRoot).congr fun i => ?_
  have hu := (a i).pair.2.1.trans (a i).pair.2.2.1
  have hu' := (a i).pair.2.2.2.1.trans (by norm_num : (1:ℝ)/2 < 1)
  have ht := prob_pos hu hu' (p i)
  have he' : ∀ r : ℝ, 0 < r → Real.sqrt r * r⁻¹ = (Real.sqrt r)⁻¹ := by
    intro r hr
    have hp := Real.sqrt_pos_of_pos hr
    field_simp
    exact Real.sq_sqrt hr.le
  rw [Rat.cast_inv,he,he' _ ht]

variable {I : ι → Type} [∀ i, Numbering (I i)] [∀ i, Catalogue (I i)] [∀ i, Fintype (I i)]
  {P Q X : ∀ i, Bits (I i)}

theorem stateReal (h : Parameters s a) (e : Enum s I)
    (hx : Known s X) (hp : Known s P) (hq : Known s Q) :
    Radical s (hashRad a) (fun i => state (a i).u (γ (a i).x) (X i) (P i) (Q i)) := by
  have v := inner s I
  have he := e.up I
  exact Radical.prod (f := fun i j => rho (a i).u (γ (a i).x) (X i j) (P i j) (Q i j))
    e ((h.up I).rhoReal ((hx.up I).app he v) ((hp.up I).app he v)
      ((hq.up I).app he v)) h.hashRoot

theorem invRoot (h : Parameters s a) (e : Enum s I) (hp : Known s P) :
    Radical s (hashRad a) (fun i => (root (a i).u (P i))⁻¹) := by
  refine (Radical.prod (f := fun i j => (Real.sqrt (QGapHash.prob (a i).u (P i j)))⁻¹) e
    ((h.up I).invSqrt ((hp.up I).app (e.up I) (inner s I))) h.hashRoot).congr fun i => ?_
  rw [Finset.prod_inv_distrib]
  rfl

end Parameters
end QuantumCapacity.Effective
end
