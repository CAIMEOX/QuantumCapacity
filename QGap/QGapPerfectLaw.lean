import QGapPerfectRepresentatives
import QGapFlagBridgeLaw

/-!
# Q6. The actual flags, jointly with all identifiers and data bits

The order on the finite edge set is the numbering used by `sample`. The
argument works for any semantic map, including maps entangling all identifiers
in all tables. Sample one seed per edge. Its right endpoint uses that same
representative, while the two physical flags are tossed independently.
-/

open Finset QGap.Resampling QGap.Readback.Tags QGap.FlagBridge
open scoped Classical
noncomputable section
namespace QGap.Perfect

structure Levels where
  γ : ℝ
  τ : ℝ
  ρ : ℝ
  γ_lo : 0 ≤ γ
  γ_hi : γ < 1
  τ_lo : 0 ≤ τ
  τ_hi : 2*τ ≤ 1
  ρ_lo : 0 < ρ
  ρ_hi : 2*ρ < 1

abbrev Source (K ι : Type) := K × (ι → Bool) × (ι → Seed)

def uniform (K : Type) [Fintype K] [Nonempty K] : Law K where
  mass _ := (Fintype.card K : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have h : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [h]

def independent {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    (P : ι → Law A) : Law (ι → A) where
  mass w := ∏ i, (P i).mass (w i)
  nonneg w := prod_nonneg fun _ _ => Law.nonneg ..
  total := by
    rw [← Fintype.prod_sum (fun i a => (P i).mass a)]
    simp only [Law.total, prod_const_one]

def fair (ι : Type) [Fintype ι] [DecidableEq ι] := independent (fun _ : ι => uniform Bool)

lemma fair_mass {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Bool) :
    (fair ι).mass x = ∏ _ : ι, (1/2 : ℝ) := by
  simp [fair, independent, uniform]

variable {ι K A : Type} [Fintype ι] [LinearOrder ι] [Fintype K] [Nonempty K] [Fintype A]
  (l : Levels) (p : Equiv.Perm ι) (tag : K → ι → A)

def seeds (k : K) := independent (fun i => repLaw (tag k i))

def inputLaw : Law (Source K ι) where
  mass w := (uniform K).mass w.1 * ((fair ι).mass w.2.1 * (seeds tag w.1).mass w.2.2)
  nonneg _ := mul_nonneg (Law.nonneg ..) (mul_nonneg (Law.nonneg ..) (Law.nonneg ..))
  total := by
    simp only [Fintype.sum_prod_type, ← mul_sum, Law.total, mul_one]

def value (w : Source K ι) (i : ι) := rep (tag w.1 i) (w.2.2 i)

def experiment : Experiment ι (Source K ι) where
  P := inputLaw tag
  X w := w.2.1
  Y w i := w.2.1 (p.symm i)
  u := value tag
  v w i := value tag w (p.symm i)
  u_range _ _ := rep_range ..
  v_range _ _ := rep_range ..
  γ := l.γ
  τ := l.τ
  ρ := l.ρ
  γ_lo := l.γ_lo
  γ_hi := l.γ_hi
  τ_lo := l.τ_lo
  τ_hi := l.τ_hi
  ρ_lo := l.ρ_lo
  ρ_hi := l.ρ_hi

@[simp] theorem Y_matched (w : Source K ι) (i : ι) :
    (experiment l p tag).Y w (p i) = (experiment l p tag).X w i := by
  simp [experiment]

@[simp] theorem v_matched (w : Source K ι) (i : ι) :
    (experiment l p tag).v w (p i) = (experiment l p tag).u w i := by
  simp [experiment]

def flagsLaw := sample (inputLaw tag) (experiment l p tag).flags

def common (f : Flags ι) := ∏ i, pairMass (f (false,i)) (f (true,p i))

lemma pmass_matched (w : Source K ι) (f : Flags ι) :
    pmass ((experiment l p tag).flags.prob w) f =
    ∏ i, coin (meanFlag (value tag w i)) (f (false,i)) *
      coin (meanFlag (value tag w i)) (f (true,p i)) := by
  let right := fun j => coin (meanFlag (value tag w (p.symm j))) (f (true,j))
  rw [pmass, Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib, mul_comm]
  congr 1
  exact (Equiv.prod_comp p right).symm.trans (prod_congr rfl fun i _ => by simp [right])

theorem mix_flags (k : K) (x : ι → Bool) (f : Flags ι) :
    (∑ s, (seeds tag k).mass s * pmass ((experiment l p tag).flags.prob (k,x,s)) f) =
      common p f := by
  let g := fun (i : ι) (s : Seed) => (repLaw (tag k i)).mass s *
    (coin (meanFlag (rep (tag k i) s)) (f (false,i)) *
     coin (meanFlag (rep (tag k i) s)) (f (true,p i)))
  calc
    _ = ∑ s : ι → Seed, ∏ i, g i (s i) := by
      apply Fintype.sum_congr
      intro s
      rw [pmass_matched]
      simp only [seeds, independent, value, g, prod_mul_distrib]
    _ = ∏ i, ∑ s, g i s := (Fintype.prod_sum g).symm
    _ = _ := prod_congr rfl fun _ _ => pair_mass ..

/-- Every full atom after forgetting the shared representatives. -/
theorem joint_atom (k : K) (x : ι → Bool) (f : Flags ι) :
    (∑ s, (flagsLaw l p tag).mass ((k,x,s),f)) =
      (uniform K).mass k * (fair ι).mass x * common p f := by
  simp only [flagsLaw, sample, inputLaw, mul_assoc, ← mul_sum, mix_flags]

theorem W_common (f : Flags ι) : (experiment l p tag).W.p f = common p f := by
  change (∑ w : Source K ι, (flagsLaw l p tag).mass (w,f)) = _
  simp only [Fintype.sum_prod_type, joint_atom, ← sum_mul, ← mul_sum, Law.total, mul_one, one_mul]

/-- The entire identifier vector and all X bits remain independently uniform
given any value of the complete physical flag string. -/
theorem given_atom (k : K) (x : ι → Bool) (f : Flags ι) :
    (∑ s, ((experiment l p tag).given f).p (k,x,s)) =
      (uniform K).mass k * (fair ι).mass x := by
  let e := experiment l p tag
  change (∑ s, (flagsLaw l p tag).mass ((k,x,s),f) / e.W.p f) = _
  rw [← sum_div, joint_atom, ← W_common l p tag f]
  exact mul_div_cancel_right₀ _ (e.W_pos f).ne'

theorem given_E (f : Flags ι) (g : K → (ι → Bool) → ℝ) :
    ((experiment l p tag).given f).E (fun w => g w.1 w.2.1) =
      E (uniform K) (fun k => E (fair ι) (g k)) := by
  simp only [QGapNoise.Law.E, QGapNoise.Law.raw, Fintype.sum_prod_type, ← sum_mul,
    given_atom, E, mul_sum, mul_assoc]

#print axioms joint_atom
#print axioms W_common
#print axioms given_atom
#print axioms given_E
end QGap.Perfect
