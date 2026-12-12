import QGapPerfectLaw
import QGapFlagBridgeSignal

/-!
# Q6. Pair factorization for the actual conditional signal matrices

The permutation reorders the right register. The equality is entrywise for
arbitrary masks. In particular the two-site block is exactly `pairDensity`,
with the independent BSC noise already averaged by `total_physical`.
-/

open Finset QGap.Resampling QGap.FlagBridge QGap.FlagBridge.Experiment QGapSignals QGap.Activity
open QGapNoise (spin)
noncomputable section
namespace QGap.Perfect
variable {ι K A : Type} [Fintype ι] [LinearOrder ι] [Fintype K] [Nonempty K] [Fintype A]
 (l : Levels) (p : Equiv.Perm ι) (tag : K → ι → A)

lemma fair_prod (g : ι → Bool → ℝ) :
    E (fair ι) (fun x => ∏ i, g i (x i)) = ∏ i, ∑ x : Bool, (1/2:ℝ)*g i x := by
  rw [Fintype.prod_sum (fun i x => (1/2:ℝ)*g i x)]
  simp only [E,fair_mass,prod_mul_distrib]

theorem given_prod (f : Flags ι) (g : ι → Bool → ℝ) :
    ((experiment l p tag).given f).E (fun w => ∏ i, g i (w.2.1 i)) =
      ∏ i, ∑ x : Bool, (1/2:ℝ)*g i x := by
  refine (given_E l p tag f (fun _ x => ∏ i, g i (x i))).trans ?_
  rw [E_const,fair_prod]

abbrev PairIdx := Fin 2 × Fin 2

def observed (t u γ : ℝ) (a j : Prop) [Decidable a] [Decidable j]
    (r c : PairIdx) (x : Bool) : ℝ :=
  (if a then component t x r.1 c.1 else vac r.1 c.1) *
  (if j then singleDensity u (γ*spin x) r.2 c.2 else vac r.2 c.2)

def blockEntry (t u γ : ℝ) (a j : Prop) [Decidable a] [Decidable j] (r c : PairIdx) : ℝ :=
  if a then (if j then pairDensity t u γ r c else singleDensity t 0 r.1 c.1 * vac r.2 c.2)
  else vac r.1 c.1 * (if j then singleDensity u 0 r.2 c.2 else vac r.2 c.2)

lemma avg_one (t u γ : ℝ) (a j : Prop) [Decidable a] [Decidable j] (r c : PairIdx) :
    (∑ x : Bool, (1/2:ℝ) * observed t u γ a j r c x) = blockEntry t u γ a j r c := by
  by_cases ha : a <;> by_cases hj : j <;>
    simp [ha,hj,observed,blockEntry,component,singleDensity,pairDensity,productKet,spin] <;>
    ring_nf

def pairIndex (r : Basis (ι ⊕ ι)) (i : ι) : PairIdx := (r (.inl i),r (.inr (p i)))
variable (q : Probe (experiment l p tag))

lemma entry_fixed (L J : Finset ι) (w : Source K ι) (r c : Basis (ι ⊕ ι)) :
    q.perInput L J w r c = ∏ i, observed q.t q.u l.γ (i ∈ L) (p i ∈ J)
      (pairIndex p r i) (pairIndex p c i) (w.2.1 i) := by
  let b := fun j => if j ∈ J then singleDensity q.u
        ((experiment l p tag).γ * spin ((experiment l p tag).Y w j)) (r (.inr j)) (c (.inr j))
      else vac (r (.inr j)) (c (.inr j))
  simp only [Probe.perInput,Matrix.of_apply,observed,pairIndex,prod_mul_distrib]
  rw [← Equiv.prod_comp p b]
  simp only [b,Y_matched]
  rfl

theorem physical_pairs (f : Flags ι) (L J : Finset ι) (r c : Basis (ι ⊕ ι)) :
    reset (sites L J) (q.total f) r c = ∏ i, blockEntry q.t q.u l.γ (i ∈ L) (p i ∈ J)
      (pairIndex p r i) (pairIndex p c i) := by
  rw [q.total_physical]
  simp only [average, Matrix.of_apply, entry_fixed]
  refine (given_prod l p tag f (fun i => observed q.t q.u l.γ (i ∈ L) (p i ∈ J)
      (pairIndex p r i) (pairIndex p c i))).trans ?_
  exact prod_congr rfl (fun _ _ => avg_one ..)

#print axioms avg_one
#print axioms physical_pairs
end QGap.Perfect
