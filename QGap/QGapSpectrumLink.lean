import QGapSpectrum
import QGapPredictor

/-!
# Combining Q8.2 and Q8.3

The operator and cost hypotheses of round_centered are discharged by the
three averaged bounds (20). The remaining entropy and coupling inputs are
kept explicit.
-/

noncomputable section
namespace QGapSpectrum

def Law.toPredictor {Ω : Type*} [Fintype Ω] (μ : Law Ω) : QGapPredictor.Law Ω :=
  ⟨μ.wt, μ.nonneg, μ.mass⟩

def Slice.attach {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (p : Slice Ω I J)
    (star : Ω → I → Bool) (hu : p.μ.toPredictor.Uniform star)
    (ρ γ : ℝ) : QGapPredictor.Slice Ω I J :=
  ⟨p.μ.toPredictor, star, hu, p.original, p.Y, p.hy, p.c ρ √γ⟩

/-- Equation (21) with the projection step included. -/
theorem round_spectrum {Z : Type*} [Fintype Z]
    {O I J : Z → Type*} [∀ z, Fintype (O z)]
    [∀ z, Fintype (I z)] [∀ z, DecidableEq (I z)]
    [∀ z, Fintype (J z)] [∀ z, DecidableEq (J z)]
    (ν : Law Z) (p : ∀ z, Slice (O z) (I z) (J z))
    (star : ∀ z, O z → I z → Bool) (hu : ∀ z, (p z).μ.toPredictor.Uniform (star z))
    {N ρ γ U_A U_B E_L w₀ Λ z₀ : ℝ}
    (hn : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ : 0 < γ)
    (hEL : 0 ≤ E_L) (hsize : ∀ z, (Fintype.card (J z) : ℝ) ≤ N)
    (hA : ν.avg (fun z => f2 (off (p z).A)) ≤ U_A*N)
    (hB : ν.avg (fun z => f2 (off (p z).B)) ≤ U_B*N)
    (hL : N*(1-E_L) ≤ ν.avg (fun z => f2 (p z).L))
    (hmask : ν.avg (fun z => N - Fintype.card (J z)) ≤ 2*ρ*N)
    (hcoup : ν.avg (fun z => ((p z).attach (star z) (hu z) ρ γ).coupling) ≤ w₀*N)
    (hbias : ν.avg (fun z => ∑ i, ((p z).a i)^2) ≤ 2*Λ*z₀*N) :
    let K := (1+ρ)/√γ
    let D := 2*(D₀ ρ γ U_A U_B E_L+ρ) + 4*K*(4*w₀ + 2*Λ*z₀)
    let data := fun z => (p z).attach (star z) (hu z) ρ γ
    ∃ t : ∀ z, (data z).Assignment K,
      ν.avg (fun z => (data z).total (t z) N) / N ≤ 2*ρ + 10000*D + 4*√D + 4*K*w₀ := by
  obtain ⟨hop, _, hcenter⟩ := conditional ν p hn hρ hρ1 hγ hEL hsize hA hB hL
  exact QGapPredictor.round_centered ν.toPredictor
    (fun z => (p z).attach (star z) (hu z) ρ γ) (fun z => (p z).a)
    (K := (1+ρ)/√γ) (D₀ := D₀ ρ γ U_A U_B E_L) (Λ := Λ) (z₀ := z₀)
    hn (by positivity) hsize hop (fun z => (p z).hx) hmask hcenter hcoup hbias

#print axioms round_spectrum
end QGapSpectrum

