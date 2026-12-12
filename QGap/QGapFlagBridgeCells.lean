import QGapFlagBridgeSeeds
import QGapSpectrumBridgeFourth

/-!
# Conditioning on a record in a finite mixture

The entropy in Resampling is defined using probabilities of pairs of
symbols. Noise uses a difference of two entropies of partitions. An
arbitrary common experiment identifies these conventions by the posterior
ratio on its support. The outer index or a conditional cell may have
probability zero.
-/
open Finset Real QGap.Resampling QGap.Readback
open scoped Classical
noncomputable section
namespace QGap.FlagBridge

section Conditional
variable {σ κ ω A B : Type} [Fintype σ] [Fintype κ] [Fintype ω]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

structure Mixture (σ κ ω : Type) [Fintype σ] [Fintype κ] [Fintype ω] where
  P : Law σ
  W : QGapNoise.Law κ
  branch : κ → QGapNoise.Law ω
  idx : σ → κ
  pt : σ → ω
  split : ∀ g : κ → ω → ℝ,
    E P (fun s => g (idx s) (pt s)) = W.E (fun i => (branch i).E (g i))

namespace Mixture
variable (M : Mixture σ κ ω)

def Fits (z : σ → A) (Z : κ → QGapNoise.Obs ω) : Prop :=
  ∀ s t, z t = z s ↔ M.idx t = M.idx s ∧ M.pt t ∈ (Z (M.idx s)).cell (M.pt s)

omit [Fintype A] in
lemma cell_mass {z : σ → A} {Z : κ → QGapNoise.Obs ω} (h : M.Fits z Z) (s : σ) :
    E M.P (fun t => if z t = z s then 1 else 0) =
    M.W.p (M.idx s) * (M.branch (M.idx s)).mass ((Z (M.idx s)).cell (M.pt s)) := by
  let c := (Z (M.idx s)).cell (M.pt s)
  let g (i : κ) (u : ω) : ℝ := if i = M.idx s ∧ u ∈ c then 1 else 0
  rw [E_congr M.P (g := fun t => g (M.idx t) (M.pt t)) (fun t => by
    simp only [g,c,h s t]), M.split g]
  rw [QGapNoise.Law.E,QGapNoise.Law.raw,sum_eq_single (M.idx s)]
  · congr 1
    simp [QGapNoise.Law.E,QGapNoise.Law.raw,g,c,QGapNoise.Law.mass]
  · intro i _ hi
    simp [g,hi,QGapNoise.Law.E,QGapNoise.Law.raw]
  · simp

omit [Fintype A] in
lemma marginal_eq (P : Law σ) (z : σ → A) (x : σ → B) (s : σ) :
    marginal P z x (z s) = E P (fun t => if z t = z s then 1 else 0) := by
  unfold marginal joint
  rw [← E_sum P (fun b t => if z t = z s then (if x t = b then 1 else 0) else 0)]
  apply E_congr
  intro t
  by_cases h : z t = z s <;> simp [h]

omit [Fintype A] [Fintype B] in
lemma pair_eq (P : Law σ) (z : σ → A) (x : σ → B) (s : σ) :
    joint P z x (z s) (x s) =
    E P (fun t => if (z t,x t) = (z s,x s) then 1 else 0) := by
  apply E_congr
  intro t
  by_cases h : z t = z s <;> simp [h]

omit [Fintype A] in
lemma log_posterior {z : σ → A} {x : σ → B} {Z X : κ → QGapNoise.Obs ω}
    (hz : M.Fits z Z) (hx : M.Fits (fun t => (z t,x t)) X)
    (s : σ) (hs : 0 < M.P.mass s) :
    log (posterior M.P z x (z s) (x s)) =
    log ((M.branch (M.idx s)).mass ((X (M.idx s)).cell (M.pt s))) -
      log ((M.branch (M.idx s)).mass ((Z (M.idx s)).cell (M.pt s))) := by
  have h := (joint_pos_iff M.P z x (z s) (x s)).mpr ⟨s,hs,rfl,rfl⟩
  have h' := h.trans_le (joint_le_marginal M.P z x (z s) (x s))
  rw [posterior,log_div h.ne' h'.ne']
  rw [pair_eq,M.cell_mass hx] at h ⊢
  rw [marginal_eq,M.cell_mass hz] at h' ⊢
  have hn := left_ne_zero_of_mul h.ne'
  rw [log_mul hn (right_ne_zero_of_mul h.ne'),log_mul hn (right_ne_zero_of_mul h'.ne')]
  ring

theorem entropy {z : σ → A} {x : σ → B} {Z X : κ → QGapNoise.Obs ω}
    (hz : M.Fits z Z) (hx : M.Fits (fun t => (z t,x t)) X) :
    condH M.P z x = M.W.E (fun i => (M.branch i).H (X i) - (M.branch i).H (Z i)) := by
  let g (i : κ) (u : ω) :=
    log ((M.branch i).mass ((X i).cell u)) - log ((M.branch i).mass ((Z i).cell u))
  have he : E M.P (fun s => log (posterior M.P z x (z s) (x s))) =
      E M.P (fun s => g (M.idx s) (M.pt s)) := by
    apply le_antisymm
    · exact E_mono_support M.P fun s hs => (M.log_posterior hz hx s hs).le
    · exact E_mono_support M.P fun s hs => (M.log_posterior hz hx s hs).ge
  rw [entropy_log, M.split g] at he
  apply mul_left_cancel₀ ln2.ne'
  rw [← neg_inj, he, ← M.W.E_mul, ← neg_one_mul, ← M.W.E_mul]
  apply M.W.E_congr
  intro i _
  unfold QGapNoise.Law.H
  rw [mul_sub,mul_div_cancel₀ _ ln2.ne',mul_div_cancel₀ _ ln2.ne',
    ← QGapNoise.Law.E_sub, ← QGapNoise.Law.E_mul]
  apply (M.branch i).E_congr
  intro w _
  unfold g
  ring

end Mixture
end Conditional
#print axioms Mixture.entropy
end QGap.FlagBridge
