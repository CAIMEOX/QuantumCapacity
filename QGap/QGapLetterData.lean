import QGapFlagBridgePrice

/-! A local alphabet and its relation to an arbitrary joint experiment.
No assumptions are made on the image law of the encoding. -/
noncomputable section
open Finset QGap.Resampling QGap.FlagBridge QGap.Small
namespace QGap.Letter

structure Data (X S G K Z : Type) where
  Xbit : X → S × G → Bool
  Ybit : X → S × G → Bool
  u : X → S × G → ℚ
  v : X → S × G → ℚ
  root : X → S → K
  hash : (S × G → Bool) → Z
  u_mem : ∀ x i, u x i ∈ Set.Icc 0 1
  v_mem : ∀ x i, v x i ∈ Set.Icc 0 1

namespace Data
variable {X S G K Z Ω N : Type} [Fintype Ω] (d : Data X S G K Z)

def message (x : N → X) : (N × S → K) × (N → Z) :=
  (fun i => d.root (x i.1) i.2, fun n => d.hash (d.Xbit (x n)))

structure Realizes (e : Experiment ((N × S) × G) Ω) (enc : Ω → N → X) : Prop where
  x_eq : ∀ w n s g, e.X w ((n,s),g) = d.Xbit (enc w n) (s,g)
  y_eq : ∀ w n s g, e.Y w ((n,s),g) = d.Ybit (enc w n) (s,g)
  u_eq : ∀ w n s g, e.u w ((n,s),g) = d.u (enc w n) (s,g)
  v_eq : ∀ w n s g, e.v w ((n,s),g) = d.v (enc w n) (s,g)

variable [Fintype N] [DecidableEq N] [Fintype X]
def experiment (a : Plan) (P : Law (N → X)) : Experiment ((N × S) × G) (N → X) where
  P := P
  X w i := d.Xbit (w i.1.1) (i.1.2,i.2)
  Y w i := d.Ybit (w i.1.1) (i.1.2,i.2)
  u w i := d.u (w i.1.1) (i.1.2,i.2)
  v w i := d.v (w i.1.1) (i.1.2,i.2)
  u_range _ _ := d.u_mem _ _
  v_range _ _ := d.v_mem _ _
  γ := γ a.x
  τ := a.τ
  ρ := ρ a.x
  γ_lo := a.tiny.hγ.le
  γ_hi := by nlinarith only [a.tiny.hsmall]
  τ_lo := a.τ_bounds.1.le
  τ_hi := by
    have h : (γ a.x)^6 ≤ (γ a.x)^2 :=
      pow_le_pow_of_le_one a.tiny.hγ.le (by nlinarith only [a.tiny.hsmall]) (by decide)
    linarith only [h,a.τ_bounds.2,a.tiny.hsmall]
  ρ_lo := a.tiny.hρ
  ρ_hi := by linarith only [a.tiny.hρ,a.tiny.hrho]

lemma realizes_id (a : Plan) (P : Law (N → X)) : d.Realizes (d.experiment a P) id :=
  ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

end Data

variable {X Ω : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
def push (P : Law Ω) (enc : Ω → X) : Law X where
  mass x := ∑ w, if enc w = x then P.mass w else 0
  nonneg x := sum_nonneg fun w _ => by split; exact P.nonneg _; exact le_rfl
  total := by rw [sum_comm]; simp [P.total]

lemma push_id (P : Law X) : push P id = P := by
  cases P
  simp [push]

lemma push_eq (P : Law Ω) (enc : Ω → X) {R : Type} [Semiring R] [Algebra ℝ R]
    (f : X → R) :
    (∑ x, algebraMap ℝ R ((push P enc).mass x) * f x) =
      ∑ w, algebraMap ℝ R (P.mass w) * f (enc w) := by
  simp only [push,map_sum,sum_mul]
  rw [sum_comm]
  simp [apply_ite]

#print axioms Data.realizes_id
#print axioms push_eq
end QGap.Letter
