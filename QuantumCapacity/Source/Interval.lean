import QuantumCapacity.Source.Laws
import QuantumCapacity.Signal.Capacity

/-! From a perfect action or the universal rejection promise to a
two-bit margin for ordinary capacity. All orderings below are arbitrary,
but fixed before either premise is supplied. -/
noncomputable section
namespace QuantumCapacity.Source
open QGap.Small QGap.Readback QGap.Perfect QGap.Resampling
open scoped Classical
set_option synthInstance.maxSize 16000
set_option maxHeartbeats 1500000

@[instance_reducible] def finiteOrder (V : Type) [Fintype V] : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

variable {I G T : Type} [Fintype I] [Fintype G] [DecidableEq G] [Nonempty G] [Fintype T]
  (a : Plan) (H : ℕ) [NeZero H] (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)

abbrev Orders := Signal.Order (a.Alpha H W test μ) (Fin H) G (Bits a.k)
    (QGapHash.Bits (Fin (a.hash H)))

def threshold := Signal.cut a H (Signal.chargeOffset (a.Alpha H W test μ) (Fin H) G
  (Bits a.k) (QGapHash.Bits (Fin (a.hash H))))

omit [DecidableEq G] [Nonempty G] [NeZero H] in
theorem nonempty_of_zero {n : ℕ} (hn : 0 < n) (π : Action (Fin n) G)
    (h : rejection W test μ π = 0) : Nonempty (a.Alpha H W test μ) := by
  let : NeZero n := ⟨hn.ne'⟩
  let : LinearOrder ((Fin n × Fin H) × G) := finiteOrder _
  exact not_isEmpty_iff.mp (fun he => a.empty_excludes W test μ π he h)

variable {a H W} [Nonempty (a.Alpha H W test μ)]
  (o : Coordinates a H W) (M : a.Code H) (p : Orders a H W test μ)

def value := Signal.ordinary a (o.data test μ M) p

theorem high (hH : a.packing ≤ H) (hf : a.Fits W) (hm : a.HashOK M)
    {n : ℕ} (hn : 0 < n) (π : Action (Fin n) G) (h : rejection W test μ π = 0) :
    (threshold a H W test μ : ℝ) + 2 ≤ value test μ o M p := by
  let : NeZero n := ⟨hn.ne'⟩
  let : LinearOrder ((Fin n × Fin H) × G) := finiteOrder _
  obtain ⟨P,hP⟩ := o.lower test μ M hH hf.1 hm π h
  rw [Fintype.card_fin] at hP
  exact Signal.above a _ p hH hn P hP

theorem low (hH : a.packing ≤ H) (hf : a.Fits W)
    (h : ∀ n : ℕ, 0 < n → ∀ π : Action (Fin n × Fin H) G,
      (a.g:ℝ) ≤ rejection W test μ π) :
    value test μ o M p + 2 < (threshold a H W test μ : ℝ) := by
  refine Signal.below a (o.data test μ M) p hH ?_
  intro n hn P
  let : NeZero n := ⟨hn.ne'⟩
  let : LinearOrder ((Fin n × Fin H) × G) := finiteOrder _
  simpa only [Fintype.card_fin] using o.upper test μ M hH hf P (h n hn)

#print axioms high
#print axioms low
end QuantumCapacity.Source
end
