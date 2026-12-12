import QGapBuild
import QGapResetEntropy
import QGapLetterGap
import QGapPerfectPlan

/-!
# End-to-end quantitative gap, prior to rational approximation

No entropy rule, isometric-extension assumption or optimizer is an
input of this file. The same algebraic Choi matrix is used on both
sides. The finite action is not known when that matrix is fixed.
-/
open Finset QGap.Resampling QGap.Readback QGap.Perfect QGap.Letter
open scoped Classical ComplexOrder
noncomputable section
namespace QGap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1400000

section Observations

variable (p : Small.Plan) {H : ℕ} {G I T : Type} [Fintype G] [DecidableEq G]
  [Nonempty G] [Fintype I] [Fintype T] [NeZero H]
  (hg : Fintype.card G = p.d) (M : p.Code H)
  (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)

@[instance_reducible] def ordered (S : Type) [Fintype S] : LinearOrder S :=
  LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective

theorem realize_yes (hH : p.packing ≤ H) (hm : p.HashOK M)
    (n : ℕ) (hn : 0 < n) (π : Action (Fin n) G) (h : rejection W test μ π = 0) :
    let d := p.letters hg M W test μ
    ∃ P : Law (Fin n → p.Alpha H W test μ),
      (n:ℝ) * ((p.baseline H:ℝ) - p.gap H/8) ≤ d.score p P := by
  let : NeZero n := ⟨hn.ne'⟩
  let inst : LinearOrder ((Fin n × Fin H) × G) := ordered _
  let : DecidableEq ((Fin n × Fin H) × G) := inst.toDecidableEq
  have hh := p.yes_ideal hg M W test μ π (Reset.quantum _) (fun _ => rfl) hH hm h
  simpa only [Fintype.card_fin] using hh

theorem realize_no (hH : p.packing ≤ H) (hf : p.Fits W)
    (n : ℕ) (hn : 0 < n) (P : Law (Fin n → p.Alpha H W test μ))
    (hno : ∀ π : Action (Fin n × Fin H) G, (p.g:ℝ) ≤ rejection W test μ π) :
    let d := p.letters hg M W test μ
    d.score p P < (n:ℝ) * ((p.baseline H:ℝ) - p.gap H) := by
  let : NeZero n := ⟨hn.ne'⟩
  let inst : LinearOrder ((Fin n × Fin H) × G) := ordered _
  let : DecidableEq ((Fin n × Fin H) × G) := inst.toDecidableEq
  have hh := p.no_ideal hg M W test μ (Reset.quantum _) (fun _ => rfl) hH P hf hno
  simpa only [Fintype.card_fin] using hh

end Observations

namespace Letter.Data
variable {X S G K Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  [Fintype K] [DecidableEq K] [Nonempty K] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  (d : Data X S G K Z) (p : Small.Plan)

abbrev Bob (S G K Z : Type) [DecidableEq S] [DecidableEq G] :=
  Packet (S × G) ((S → K) × Z)
abbrev Eve (S G : Type) [DecidableEq S] [DecidableEq G] :=
  Packet (S × G) Unit

def machine := Build.price (d.ratFee p) (d.xi p) (d.zeta p)
def priceOffset := QGapFee.shift (d.ratFee p)
def compilerOffset := Build.gain (d.ratFee p) (Bob S G K Z) (Eve S G)

theorem legal : (d.machine p).ok :=
  Build.price_valid (d.ratFee p) (d.xi_states p) (d.zeta_states p)

theorem high {n : ℕ} (hn : 0 < n) (P : Law (Fin n → X)) :
    d.score p P / n + d.priceOffset p + d.compilerOffset p - 2 ≤
      (d.machine p).block n / n :=
  Build.lower (d.xi_states p) (d.zeta_states p) (d.fee p) (d.ratFee p)
    (d.ratFee_bound p) hn P

theorem low {n : ℕ} (hn : 0 < n) {v : ℝ}
    (hv : ∀ P : Law (Fin n → X), d.score p P ≤ n*v) :
    (d.machine p).block n / n ≤ v + d.priceOffset p + d.compilerOffset p + 3 :=
  Build.upper (d.xi_states p) (d.zeta_states p) (d.fee p) (d.ratFee p)
    (d.ratFee_bound p) hn hv

end Letter.Data

section Gap

variable (p : Small.Plan) {H : ℕ} {G I T : Type} [Fintype G] [DecidableEq G]
  [Nonempty G] [Fintype I] [Fintype T] [NeZero H]
  (hg : Fintype.card G = p.d) (M : p.Code H)
  (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
  [Nonempty (p.Alpha H W test μ)]

/-- Equation (35), with the actual Choi matrix, the hash fixed before
both input cases, the positive witness and the universal finite-block
converse. The test, dimensions, flags and prices are shared. -/
theorem equation35 (hH : p.packing ≤ H) (hm : p.HashOK M) (hf : p.Fits W) :
    let d := p.letters hg M W test μ
    let J := d.machine p
    let R := (p.offset H (d.priceOffset p) (d.compilerOffset p) : ℝ)
    J.ok ∧
    (∀ n : ℕ, 0 < n → ∀ π : Action (Fin n) G, rejection W test μ π = 0 →
      R - p.gap H/4 ≤ J.block n / n) ∧
    (∀ n : ℕ, 0 < n →
      (∀ π : Action (Fin n × Fin H) G, (p.g:ℝ) ≤ rejection W test μ π) →
      J.block n / n ≤ R - 7*p.gap H/8) := by
  intro d J R
  have hgap : 64 < p.gap H := (p.packed hH).1.trans_le (p.gap_bounds H).1
  have hR : R = (p.baseline H:ℝ) + d.priceOffset p + d.compilerOffset p := by
    simp only [R,Small.Plan.offset,Nat.cast_add]
  refine ⟨d.legal p,?_,?_⟩
  · intro n hn π h
    obtain ⟨P,hP⟩ := realize_yes p hg M W test μ hH hm n hn π h
    have hscore : (p.baseline H:ℝ) - p.gap H/8 ≤ d.score p P / n :=
      (le_div_iff₀' (by positivity : 0 < (n:ℝ))).mpr hP
    exact le_trans (by linarith only [hgap,hR,hscore]) (d.high p hn P)
  · intro n hn hno
    have hv (P : Law (Fin n → p.Alpha H W test μ)) :
        d.score p P ≤ (n:ℝ) * ((p.baseline H:ℝ) - p.gap H) :=
      (realize_no p hg M W test μ hH hf n hn P hno).le
    exact (d.low p hn hv).trans (by linarith only [hgap,hR])

end Gap
#print axioms realize_yes
#print axioms realize_no
#print axioms equation35
end QGap
