import QGapFlagBridgeSignal
import QGapSmallReadback

/-!
# Strict upper score bound with the classical and quantum blocks expanded

For a fixed finite input law, the definitions are the entropy expansion
of Bob's classical label and hash given the public flags, followed by
the quantum conditional entropy. No separate upper bound on that
increment is supplied.
-/
open Real QGap.Resampling QGap.Readback QGap.FlagBridge
noncomputable section
namespace QGap.Small.Plan

variable (a : Plan) {V G I T J Z Ω : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype G] [Nonempty G] [LinearOrder (V × G)] [Fintype I] [Fintype T] [Fintype Ω]
  [Fintype Z] [DecidableEq Z]
  {H n : ℕ} (hH : a.packing ≤ H)
  (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
  (hdim : Fintype.card G = a.d) (hcount : Fintype.card I = a.L)
  (hw : totalLength W = a.W) (hv : Fintype.card V = n*H)
  (e : Experiment (V × G) Ω)
  (hg : e.γ = γ a.x) (hr : e.ρ = ρ a.x) (hτ : e.τ = a.τ)
  (M : Activity.MatrixEntropy ((V × G) ⊕ (V × G)))
  (labels : Ω → Word G → V → (Fin a.k → Bool) × J)
  (hd : ∀ w, 0 < e.P.mass w → Decodes W (labels w) (e.u w) (e.v w))
  (hp : ∀ w, 0 < e.P.mass w → ∀ t, 0 < μ.mass t → ∀ v, test t (reported W (labels w) v))
  (hs : ∀ w i j, e.u w i ≠ e.v w j → (a.Δ:ℝ) ≤ |(e.u w i : ℝ) - (e.v w j : ℝ)|)
  (map : ((V × G) → Bool) → Z) (hlen : Fintype.card Z ≤ 2^(n*a.hash H))

def expandedScore :=
  let q := a.probe e hτ M.principles
  q.adjusted (q.increment (fun w => (roots (labels w),map (e.X w))))

include hH hdim hcount hw hv hg hr hd hp hs hlen

theorem strict_expanded (hno : ∀ p : Action V G, (a.g:ℝ) ≤ Readback.rejection W test μ p) :
    a.expandedScore e hτ M labels map < n*((a.baseline H:ℝ)-a.gap H) :=
  a.strict_score hH W test μ hdim hcount hw hv e hg hr hτ M.principles labels hd hp hs
    map hlen ((a.probe e hτ M.principles).increment_le M rfl
      (fun w => (roots (labels w),map (e.X w)))) hno

/-- The direct inequality on the two mixtures of the physical letters.
The block entropies on both sides use the same original flag posterior. -/
theorem strict_physical (hno : ∀ p : Action V G, (a.g:ℝ) ≤ Readback.rejection W test μ p) :
    let q := a.probe e hτ M.principles
    q.bob (fun w => (roots (labels w),map (e.X w))) - q.eve - q.averageCorrection -
      e.τ * QGapSignals.bitH q.t * e.γ^2 * (e.totalRate + q.β*e.totalCost) <
        n*((a.baseline H:ℝ)-a.gap H) := by
  dsimp only
  rw [← Experiment.Probe.adjusted_physical]
  exact a.strict_expanded hH W test μ hdim hcount hw hv e hg hr hτ M labels hd hp hs map hlen hno

#print axioms strict_physical
#print axioms strict_expanded
end QGap.Small.Plan
