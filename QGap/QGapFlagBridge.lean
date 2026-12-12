import QGapFlagBridgeSelect

/-!
# Q11–Q12 on the explicit input-conditioned experiment

Start from one original data law. No matching, posterior, sample,
conditional entropy of the enlarged record, or signal interpolation
bound is supplied to the theorem. The remaining hypotheses on the
quantum score are collected in High.
-/
open Finset Real QGap.Resampling QGap.Readback QGap.Readback.Tags
noncomputable section
namespace QGap.FlagBridge.Experiment

variable {V G I Tst J Ω : Type} [Fintype Ω] [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype G] [Nonempty G] [LinearOrder (V × G)] [Fintype I] [Fintype Tst]
  (e : Experiment (V × G) Ω)

omit [Nonempty V] [DecidableEq V] [Nonempty G] in
lemma positive_base (b : Base (V × G) Ω) (hb : 0 < e.base.mass b) :
    0 < e.P.mass b.1 := by
  rcases (e.P.nonneg b.1).eq_or_lt with h | h
  · simp [base,product,← h] at hb
  · exact h

variable (W : I → Word G) (test : Tst → (I → Bool) → Prop) (μ : Law Tst)
  {k : ℕ} (hk : 0 < k) (C : Ω → Word G → V → (Fin k → Bool) × J)
  (hd : ∀ w, 0 < e.P.mass w → Decodes W (C w) (e.u w) (e.v w))
  (hpass : ∀ w, 0 < e.P.mass w → ∀ a, 0 < μ.mass a → ∀ i, test a (reported W (C w) i))
  {F : Flags (V × G) → Finset (V × G) → ℝ} {hash h δ β θ Hextra Δ : ℝ}
  (H : e.High (fun w => roots (C w)) F (Fintype.card V * (k : ℝ)) hash h δ β θ Hextra)
  (hη : 3*e.uniformError δ β ≤ 1/2)
  (hΔ : 0 < Δ)
  (hsep : ∀ w i j, e.u w i ≠ e.v w j → Δ ≤ |(e.u w i : ℝ) - (e.v w j : ℝ)|)

include H in
/-- Equation (32) separately on the actual joint record. The same estimate
is used internally by joint_readback when selecting the single action. -/
theorem High.entropy_K [DecidableEq (Extra (V × G))] :
    Fintype.card V * ((k : ℝ) - Fintype.card G * (2*e.τ*h + 2*e.τ + 4*e.ρ)) ≤
      condH e.jointLaw e.Z (fun s => roots (C s.1.1)) := by
  have hK := H.H_K
  rw [← e.entropyF_eq (fun w => roots (C w))] at hK
  have hu := expected_size e.hU
  have hs := expected_size e.hS
  have ht := expected_size e.hT
  rw [Fintype.card_prod,Nat.cast_mul] at hK hu hs ht
  exact root_entropy e.jointLaw e.ν Prod.snd (fun s => masks s.1) e.Z
    (fun s => roots (C s.1.1)) (e.independent (fun w => roots (C w)))
    (fun m => (U m).card) (fun m => (S m).card) (fun m => (T m).card)
    (Readout U S T) (fun m => (readout_size U S T m).le)
    (fun f m r => (⟨m,r⟩,f))
    (fun s _ => ⟨⟨fun i => e.x s.1 i, fun i => e.x s.1 i, fun i => e.noisy s.1 i⟩, rfl⟩)
    hK hu hs ht

#print axioms High.entropy_K

include hk hd hpass H hη hΔ hsep

/-- A single action selected by a public record of positive mass, with
the same rule and same record used in (26), (28) and (29). -/
theorem readback_witness :
    ∃ R : Rule (V × G) Ω, e.Selected F δ β R ∧
    ∃ act : Action V G,
      (∃ s, 0 < e.jointLaw.mass s ∧ act = complete (matching e.extra (e.rule R) s)) ∧
      rejection W test μ act ≤
        Fintype.card G * totalLength W *
          tagError θ (β*e.γ^2) (e.rem δ) (e.fourthError δ β) (e5 (e.uniformError δ β)) Δ +
        Fintype.card I * (1/(2:ℝ)^k +
          √(log 2 * (Fintype.card G * (2*e.τ*h + 2*e.τ + 4*e.ρ)))) := by
  let : DecidableEq (Extra (V × G)) := Classical.typeDecidableEq _
  obtain ⟨R,sel⟩ := H.select
  refine ⟨R,sel,?_⟩
  have hK := H.H_K
  rw [← e.entropyF_eq (fun w => roots (C w))] at hK
  exact joint_readback e.base e.t masks e.ν U S T e.x e.y e.noisy (e.rule R)
    e.Utag e.Vtag (fun _ _ => rfl) (fun _ _ => rfl)
    H.positive_error hη (e.entropy_for_rule H.H_X) (sel.errors e)
    (H.inputs sel) hΔ (fun w => hsep w.1) W test μ hk (fun b => C b.1)
    (fun b hb => hd b.1 (e.positive_base b hb)) (fun b hb => hpass b.1 (e.positive_base b hb))
    (e.independent (fun w => roots (C w))) e.τ_lo H.hh.le e.ρ_lo.le e.hU e.hS e.hT hK

/-- Equation (33) from the original law and score assumptions. -/
theorem readback :
    ∃ act : Action V G,
      rejection W test μ act ≤
        Fintype.card G * totalLength W *
          tagError θ (β*e.γ^2) (e.rem δ) (e.fourthError δ β) (e5 (e.uniformError δ β)) Δ +
        Fintype.card I * (1/(2:ℝ)^k +
          √(log 2 * (Fintype.card G * (2*e.τ*h + 2*e.τ + 4*e.ρ)))) := by
  obtain ⟨_,_,act,_,hact⟩ := e.readback_witness W test μ hk C hd hpass H hη hΔ hsep
  exact ⟨act,hact⟩

#print axioms readback_witness
#print axioms readback
end QGap.FlagBridge.Experiment
