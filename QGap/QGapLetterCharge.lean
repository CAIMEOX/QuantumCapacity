import QGapLetterBridge

/-! Regrouping the charge over sites as the expected sum of a function
of one physical letter. This is the ideal real-valued fee, prior to
rational approximation and introduction of the extra register. -/
open Finset QGapCompiler QGap.Activity
open QGap.Small (Plan γ β)
open QGap.FlagBridge (Experiment)
open QGap.Readback.Tags (meanRate meanFlag price)
open QGap.Resampling (Law E)
open QGapSignals (bitH)
noncomputable section
namespace QGap.Letter

set_option synthInstance.maxSize 8192

def siteFee (a : Plan) (u v : ℚ) :=
  -(1 - meanRate v) * bitH a.u + a.τ * bitH a.t * (1 + β a.x * meanFlag u) -
    a.τ * bitH a.t * (γ a.x)^2 * (meanRate v + β a.x * price u v)

namespace Data
variable {N S G K Z X Ω : Type} [Fintype S] [Fintype G]
  [Fintype N] [LinearOrder ((N × S) × G)] [Fintype Ω]
  (d : Data X S G K Z) (a : Plan)

local instance (priority := high) chargeEq : DecidableEq ((N × S) × G) :=
  (inferInstance : LinearOrder ((N × S) × G)).toDecidableEq

def fee (x : X) := ∑ i, siteFee a (d.u x i) (d.v x i)

variable (e : Experiment ((N × S) × G) Ω) (enc : Ω → N → X) (h : d.Realizes e enc)
  (hg : e.γ = γ a.x) (hτ : e.τ = a.τ)
  (M : MatrixEntropy (((N × S) × G) ⊕ ((N × S) × G)))
  [Nonempty N] [Nonempty S] [Nonempty G]

include h hg in
lemma charge_eq (w : Ω) :
    (a.probe e hτ M.principles).charge w = ∑ n, d.fee a (enc w n) := by
  simp only [QGap.FlagBridge.Experiment.Probe.charge,Fintype.sum_prod_type,
    QGap.FlagBridge.Experiment.Probe.fee,Plan.probe,hg,hτ,h.u_eq,h.v_eq,fee,siteFee]

variable [Fintype X] [DecidableEq X] [DecidableEq N]

include h hg in
lemma charge_push :
    E e.P (a.probe e hτ M.principles).charge =
      E (push e.P enc) (fun x => ∑ n, d.fee a (x n)) := by
  simp only [E,d.charge_eq a e enc h hg hτ M]
  exact (push_eq e.P enc (fun x => ∑ n, d.fee a (x n))).symm

variable [DecidableEq S] [DecidableEq G] [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z]
  (hm : ∀ A, M.bits A = bits (vn A))

def score (P : Law (N → X)) :=
  bits (ideal P.mass (d.xi a) (d.zeta a)) + ∑ x, P.mass x * ∑ n, d.fee a (x n)

include h hg hm in
theorem score_push :
    let q := a.probe e hτ M.principles
    d.score a (push e.P enc) = q.bob (fun w => d.message (enc w)) - q.eve + E e.P q.charge :=
  congrArg₂ (· + ·) (d.bits_ideal a e enc h hg hτ M hm)
    (d.charge_push a e enc h hg hτ M).symm

include hm in
theorem score_law (P : Law (N → X)) :
    let e := d.experiment a P
    let q := a.probe e rfl M.principles
    d.score a P = q.bob d.message - q.eve + E e.P q.charge := by
  have hh := d.score_push a (d.experiment a P) id (d.realizes_id a P) rfl rfl M hm
  change d.score a (push P id) = _ at hh
  rw [push_id] at hh
  exact hh

#print axioms charge_push
#print axioms score_push
#print axioms score_law
end Data
end QGap.Letter
