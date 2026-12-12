import QGapReadbackTags

/-!
# Q3. Disjoint rational encodings and their two-flag law

The first seed bit selects the small radius, and the second selects its sign.
The radii and probability weights are rational. The formula for `pairMass`
uses the two points 1/4 and 3/4 solely to describe the common flag law.
-/

open Finset QGap.Resampling QGap.Readback.Tags
open scoped Classical
noncomputable section
namespace QGap.Perfect

abbrev Seed := Bool × Bool

def pairMass (x y : Bool) : ℝ :=
  (coin (meanFlag (1/4)) x * coin (meanFlag (1/4)) y +
   coin (meanFlag (3/4)) x * coin (meanFlag (3/4)) y) / 2

variable {A : Type} [Fintype A]

def small (a : A) : ℚ :=
  ((Fintype.equivFin A a).val + (1:ℚ)) / (4 * ((Fintype.card A : ℚ) + 1))

lemma small_bounds (a : A) : 0 < small a ∧ small a < 1/4 := by
  have h : ((Fintype.equivFin A a).val : ℚ) < Fintype.card A := by
    exact_mod_cast (Fintype.equivFin A a).isLt
  unfold small
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    linarith

lemma small_injective : Function.Injective (small (A := A)) := by
  intro a b h
  unfold small at h
  have hn : (4 * ((Fintype.card A : ℚ) + 1)) ≠ 0 := by positivity
  have he := add_right_cancel ((div_left_inj' hn).mp h)
  apply (Fintype.equivFin A).injective
  apply Fin.ext
  exact_mod_cast he

def big (a : A) := small a + 1/4

lemma big_bounds (a : A) : 1/4 < big a ∧ big a < 1/2 := by
  unfold big
  constructor <;> linarith [(small_bounds a).1, (small_bounds a).2]

def radius (a : A) (b : Bool) : ℚ := if b then small a else big a

def rep (a : A) (s : Seed) : ℚ :=
  if s.2 then 1/2 + radius a s.1 else 1/2 - radius a s.1

theorem rep_range (a : A) (s : Seed) : rep a s ∈ Set.Icc 0 1 := by
  obtain ⟨p,q⟩ := s
  obtain ⟨h1,h2⟩ := small_bounds a
  cases p <;> cases q <;> simp only [rep, radius, big, Set.mem_Icc, Bool.false_eq_true,
    ↓reduceIte] <;> constructor <;> linarith

theorem rep_injective : Function.Injective (fun z : A × Seed => rep z.1 z.2) := by
  rintro ⟨a,p,q⟩ ⟨b,r,s⟩ h
  obtain ⟨ha,ha'⟩ := small_bounds a
  obtain ⟨hb,hb'⟩ := small_bounds b
  change rep a (p,q) = rep b (r,s) at h
  cases p <;> cases q <;> cases r <;> cases s <;>
    simp [rep, radius, big] at h ⊢ <;>
    first | exact small_injective (by linarith) | linarith

theorem rep_decode {a b : A} {s r : Seed} (h : rep a s = rep b r) : a = b :=
  congrArg Prod.fst (rep_injective (a₁ := (a,s)) (a₂ := (b,r)) h)

theorem separation (A : Type) [Fintype A] : ∃ δ : ℚ, 0 < δ ∧
    ∀ (a b : A) (s r : Seed), rep a s ≠ rep b r → δ ≤ |rep a s - rep b r| := by
  let B := (A × Seed) × (A × Seed)
  let f : B → ℚ := fun z => |rep z.1.1 z.1.2 - rep z.2.1 z.2.2|
  let S := insert (1:ℚ) ((univ.image f).filter (0 < ·))
  have hs : S.Nonempty := ⟨1, mem_insert_self ..⟩
  refine ⟨S.min' hs, ?_, ?_⟩
  · rcases mem_insert.mp (min'_mem S hs) with h | h
    · rw [h]; norm_num
    · exact (mem_filter.mp h).2
  · intro a b s r h
    exact min'_le S _ (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image.mpr ⟨((a,s),(b,r)), mem_univ _, rfl⟩, abs_pos.mpr (sub_ne_zero.mpr h)⟩))

def probSmall (a : A) : ℚ := (big a ^ 2 - 1/16) / (big a ^ 2 - small a ^ 2)

lemma squares (a : A) : small a ^ 2 < 1/16 ∧ 1/16 < big a ^ 2 := by
  obtain ⟨h,h'⟩ := small_bounds a
  have hh := (big_bounds a).1
  constructor
  · nlinarith [mul_pos (sub_pos.mpr h') (show 0 < 1/4 + small a by linarith)]
  · nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < big a + 1/4 by linarith)]

theorem probSmall_bounds (a : A) : 0 < probSmall a ∧ probSmall a < 1 := by
  obtain ⟨h,h'⟩ := squares a
  have hd : 0 < big a ^ 2 - small a ^ 2 := by linarith
  unfold probSmall
  exact ⟨div_pos (by linarith) hd, (div_lt_iff₀ hd).mpr (by linarith)⟩

theorem sq_moment (a : A) :
    probSmall a * small a ^ 2 + (1 - probSmall a) * big a ^ 2 = 1/16 := by
  obtain ⟨h,h'⟩ := squares a
  have hd : big a ^ 2 - small a ^ 2 ≠ 0 := by linarith
  unfold probSmall
  field_simp
  ring

def wt (a : A) (s : Seed) : ℚ := (if s.1 then probSmall a else 1 - probSmall a) / 2

theorem wt_pos (a : A) (s : Seed) : 0 < wt a s := by
  unfold wt
  obtain ⟨h,h'⟩ := probSmall_bounds a
  split <;> linarith

theorem wt_sum (a : A) : ∑ s, wt a s = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, wt, Bool.false_eq_true, ↓reduceIte]
  ring

theorem rep_mean (a : A) : ∑ s, wt a s * rep a s = 1/2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, wt, rep, Bool.false_eq_true, ↓reduceIte]
  ring

theorem rep_second (a : A) : ∑ s, wt a s * rep a s ^ 2 = 5/16 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, wt, rep, radius, Bool.false_eq_true, ↓reduceIte]
  linear_combination sq_moment a

def repLaw (a : A) : Law Seed where
  mass s := wt a s
  nonneg s := by exact_mod_cast (wt_pos a s).le
  total := by exact_mod_cast wt_sum a

theorem pair_mass (a : A) (x y : Bool) :
    (∑ s, (repLaw a).mass s * (coin (meanFlag (rep a s)) x * coin (meanFlag (rep a s)) y)) =
    pairMass x y := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (sq_moment a)
  push_cast at h
  cases x <;> cases y <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, repLaw, wt, rep, radius, pairMass,
      coin, meanFlag, Bool.false_eq_true, ↓reduceIte] <;> push_cast
  · linear_combination h / 256
  · linear_combination -h / 256
  · linear_combination -h / 256
  · linear_combination h / 256

#print axioms rep_injective
#print axioms separation
#print axioms rep_mean
#print axioms rep_second
#print axioms pair_mass
end QGap.Perfect
