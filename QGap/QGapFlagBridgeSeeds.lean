import QGapFlagBridgeLaw

/-!
# Independent masks and the cost of revealing the U bits

The masks are jointly independent of the complete original input and the
flags. This gives the initial entropy bounds on X and K in one experiment.
-/
open Finset QGap.Resampling QGap.Readback QGap.Readback.Tags
open scoped Classical
noncomputable section
namespace QGap.FlagBridge

variable {ι Ω A : Type}

def groupSeeds : Point ι Ω ≃ (Ω × Flags ι) × Triple ι × (ι → Bool) where
  toFun s := ((s.1.1,s.2),s.1.2)
  invFun q := ((q.1.1,q.2),q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma ev_one [DecidableEq ι] [Fintype ι] (i : ι) (p : ι → ℝ) :
    QGapMasks.ev univ p (fun m => if i ∈ m then 1 else 0) = p i := by
  have h := QGapMasks.ev_insert (notMem_erase i univ) p
    (fun m => if i ∈ m then 1 else 0)
  rw [insert_erase (mem_univ _)] at h
  have z : QGapMasks.ev (univ.erase i) p (fun m => if i ∈ m then 1 else 0) = 0 :=
    (sum_eq_zero fun m hm => by
      simp [notMem_mono (mem_powerset.mp hm) (notMem_erase i univ)])
  simp only [h,z,mul_zero,zero_add,mem_insert_self,ite_true,QGapMasks.ev_const,mul_one]

namespace Experiment
variable [Fintype Ω] [LinearOrder ι] [Fintype ι] (e : Experiment ι Ω)

lemma seeds_E (g : Point ι Ω → ℝ) :
    E e.jointLaw g = E (sample e.P e.flags) (fun w =>
      E e.ν fun a => E e.μB fun b => g ((w.1,a,b),w.2)) := by
  rw [E, ← Equiv.sum_comp groupSeeds.symm]
  simp only [Fintype.sum_prod_type,E,mul_sum]
  refine sum_congr rfl fun w _ => sum_congr rfl fun f _ =>
    sum_congr rfl fun a₁ _ => sum_congr rfl fun a₂ _ => sum_congr rfl fun a₃ _ =>
    sum_congr rfl fun b _ => ?_
  let a := (a₁,a₂,a₃)
  change e.P.mass w * (e.ν.mass a * e.μB.mass b) * pmass (e.flags.prob w) f *
    g ((w,a,b),f) = e.P.mass w * pmass (e.flags.prob w) f *
    (e.ν.mass a * (e.μB.mass b * g ((w,a,b),f)))
  ring

lemma flags_E (g : Ω × Flags ι → ℝ) :
    E e.jointLaw (fun s => g (s.1.1,s.2)) = E (sample e.P e.flags) g := by
  rw [e.seeds_E]
  simp only [E_const]

lemma input_E (g : Ω → ℝ) :
    E e.jointLaw (fun s => g s.1.1) = E e.P g := by
  rw [e.seeds_E]
  have h (w : Ω) : ∑ f, pmass (e.flags.prob w) f = 1 :=
    product_normalized _ id Function.injective_id
  simp only [E_const]
  simp only [E,Fintype.sum_prod_type,sample,← sum_mul,← mul_sum,h,mul_one]

lemma masks_E (g : Triple ι → ℝ) :
    E e.jointLaw (fun s => g (masks s.1)) = E e.ν g := by
  rw [e.seeds_E]
  simp only [masks, E_const]

lemma seed_factor (g : Ω × Flags ι → ℝ) (u : Triple ι → ℝ) :
    E e.jointLaw (fun s => u (masks s.1) * g (s.1.1,s.2)) =
    E e.ν u * E e.jointLaw (fun s => g (s.1.1,s.2)) := by
  rw [e.flags_E, e.seeds_E, ← E_mul]
  apply E_congr
  intro w
  simp only [masks,E_const]
  simp only [E,← mul_assoc,← sum_mul]

variable [DecidableEq A]

lemma independent_of {M : Type} [Fintype M] [DecidableEq M] (Y : Ω → A)
    (r : Triple ι → M) (ν : Law M)
    (mass : ∀ m, E e.ν (fun t => if r t = m then 1 else 0) = ν.mass m) :
    IndependentMask e.jointLaw ν Prod.snd (fun s => r (masks s.1)) (fun s => Y s.1.1) := by
  intro f m a
  have h := e.seed_factor (fun w => if w.2 = f then (if Y w.1 = a then 1 else 0) else 0)
    (fun t => if r t = m then 1 else 0)
  rw [mass] at h
  apply Eq.trans _ h
  apply E_congr
  intro w
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

lemma independent (Y : Ω → A) :
    IndependentMask e.jointLaw e.ν Prod.snd (fun s => masks s.1) (fun s => Y s.1.1) :=
  e.independent_of Y id e.ν (fun m => by simp [E])

lemma independent_U (Y : Ω → A) :
    IndependentMask e.jointLaw e.μU Prod.snd (fun s => U (masks s.1)) (fun s => Y s.1.1) := by
  apply e.independent_of Y U e.μU
  intro m
  rw [ν,product_E]
  change E e.μU (fun a => E (product e.μST e.μST) (fun _ => if a = m then 1 else 0)) = _
  simp only [E_const]
  simp [E]

def entropyF [Fintype A] (Y : Ω → A) :=
  condH (sample e.P e.flags) Prod.snd (fun w => Y w.1)

lemma entropyF_eq [Fintype A] (Y : Ω → A) :
    condH e.jointLaw Prod.snd (fun s => Y s.1.1) = e.entropyF Y := by
  have h (f : Flags ι) (a : A) :
      joint e.jointLaw Prod.snd (fun s => Y s.1.1) f a =
        joint (sample e.P e.flags) Prod.snd (fun w => Y w.1) f a :=
    e.flags_E (fun w => if w.2 = f then (if Y w.1 = a then 1 else 0) else 0)
  simp only [entropyF,condH,marginal,h]

lemma inclusion_mixed (i : ι) :
    E e.μST (fun m => if i ∈ m then 1 else 0) ≤ 2*e.ρ := by
  have h : E e.μST (fun m => if i ∈ m then 1 else 0) =
      QGapMasks.mixed univ e.ρ (fun m => if i ∈ m then 1 else 0) := by
    simp [E,μST,QGapMasks.mixed]
  rw [h,← one_mul (QGapMasks.mixed _ _ _)]
  apply QGapNoise.Masks.mixed_upper e.ρ_lo
  intro x hx
  rw [one_mul,QGapMasks.avg,ev_one]
  exact hx.2

lemma hU : IncludedAtMost e.jointLaw (fun s => masks s.1) U (2*e.τ) := by
  intro i
  rw [e.masks_E (fun m => if i ∈ U m then 1 else 0),ν,product_E]
  change E e.μU (fun a => E (product e.μST e.μST) (fun _ => if i ∈ a then 1 else 0)) ≤ _
  simp only [E_const]
  exact le_of_eq (by simpa [E,μU,QGapMasks.ev] using ev_one i (fun _ => 2*e.τ))

lemma hS : IncludedAtMost e.jointLaw (fun s => masks s.1) S (2*e.ρ) := by
  intro i
  rw [e.masks_E (fun m => if i ∈ S m then 1 else 0),ν,product_E]
  change E e.μU (fun _ => E (product e.μST e.μST) (fun a => if i ∈ a.1 then 1 else 0)) ≤ _
  rw [E_const,product_E]
  change E e.μST (fun a => E e.μST (fun _ => if i ∈ a then 1 else 0)) ≤ _
  simp only [E_const]
  exact e.inclusion_mixed i

lemma hT : IncludedAtMost e.jointLaw (fun s => masks s.1) T (2*e.ρ) := by
  intro i
  rw [e.masks_E (fun m => if i ∈ T m then 1 else 0),ν,product_E]
  change E e.μU (fun _ => E (product e.μST e.μST) (fun a => if i ∈ a.2 then 1 else 0)) ≤ _
  rw [E_const,product_E]
  change E e.μST (fun _ => E e.μST (fun b => if i ∈ b then 1 else 0)) ≤ _
  simp only [E_const]
  exact e.inclusion_mixed i

/-- F' retains the actual masked X-bits, irrespective of dependence
among inputs and irrespective of the information in the public flags. -/
lemma first_entropy :
    e.entropyF e.X - 2*e.τ*Fintype.card ι ≤
    condH e.jointLaw e.first (fun s => e.x s.1) := by
  have h := entropy_readout e.jointLaw (fun s => (s.2,U (masks s.1))) e.first
    (fun s => e.X s.1.1) (fun u => ↥u.2 → Bool) (fun u => u.2.card)
    (fun u => by simp) (fun u t => (u.1,⟨u.2,t⟩))
    (fun s _ => ⟨fun i => e.X s.1.1 i,rfl⟩)
  rw [entropy_independent_mask _ _ _ _ _ (e.independent_U e.X),e.entropyF_eq] at h
  exact (sub_le_sub_left (expected_size e.hU) _).trans h

end Experiment
#print axioms Experiment.independent
#print axioms Experiment.first_entropy
end QGap.FlagBridge
