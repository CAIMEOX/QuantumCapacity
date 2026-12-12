import QGapPerfectDecode

/-!
# A rational grid bound for the spacing and a single hash search test

The number of possible tables can be read from the slot counts of the
individual generators. Every representative is a point of the displayed
rational grid regardless of the finite enumeration used in its definition.
-/
open Finset QGap.Resampling QGap.Readback QGap.Perfect
open scoped Classical
noncomputable section
namespace QGap.Perfect
variable {A G I : Type} [Fintype A] [Fintype G] [Fintype I]

def denominator (A : Type) [Fintype A] : ℚ := 4*((Fintype.card A : ℚ)+1)

lemma denom_pos (A : Type) [Fintype A] : 0 < denominator A := by
  unfold denominator
  positivity

lemma rep_num (a : A) (s : Seed) : ∃ n : ℤ, denominator A * rep a s = n := by
  let p : ℤ := (Fintype.equivFin A a).val + (1:ℤ)
  let k : ℤ := (Fintype.card A : ℤ) + 1
  have h : 0 < (Fintype.card A : ℚ)+1 := by positivity
  have ht : denominator A * small a = p := by
    unfold small denominator p
    push_cast
    field_simp
  have hb : denominator A * big a = ((p + k : ℤ) : ℚ) := by
    rw [big,mul_add,ht,Int.cast_add]
    unfold denominator k p
    push_cast
    ring
  have hc : denominator A * (1/2) = ((2*k:ℤ) : ℚ) := by
    unfold denominator k
    push_cast
    ring
  rcases s with ⟨b,c⟩
  cases b <;> cases c
  · refine ⟨2*k-(p+k),?_⟩
    rw [Int.cast_sub,← hc,← hb,← mul_sub]; rfl
  · refine ⟨2*k+(p+k),?_⟩
    rw [Int.cast_add,← hc,← hb,← mul_add]; rfl
  · refine ⟨2*k-p,?_⟩
    rw [Int.cast_sub,← hc,← ht,← mul_sub]; rfl
  refine ⟨2*k+p,?_⟩
  rw [Int.cast_add,← hc,← ht,← mul_add]; rfl

theorem grid_spacing (a b : A) (s r : Seed) (h : rep a s ≠ rep b r) :
    1 / denominator A ≤ |rep a s - rep b r| := by
  obtain ⟨n,hn⟩ := rep_num a s
  obtain ⟨m,hm⟩ := rep_num b r
  have he : denominator A * (rep a s - rep b r) = ((n-m:ℤ):ℚ) := by
    rw [mul_sub,hn,hm,Int.cast_sub]
  have hp := denom_pos A
  have hi : n - m ≠ 0 := by
    intro hh
    rw [hh,Int.cast_zero] at he
    exact mul_ne_zero hp.ne' (sub_ne_zero.mpr h) he
  rw [div_le_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul,he]
  exact_mod_cast Int.one_le_abs hi

abbrev tableCount (W : I → Word G) (k : ℕ) :=
  ∑ g, (2^k * (2*Fintype.card I + 1)) ^ Fintype.card (Slot W g)

lemma count_tables (W : I → Word G) (k : ℕ) :
    Fintype.card (Table W (Bits k × Aux I)) = tableCount W k := by
  simp [Table,Bits,Aux,tableCount,Fintype.card_sigma]

end QGap.Perfect

namespace QGap.Small.Plan
variable {G I : Type} [Fintype G] [Nonempty G] [Fintype I]

def fromWords (W : I → Word G) (g : ℚ) (hg : 0 < g) : Plan where
  d := Fintype.card G
  L := Fintype.card I
  W := totalLength W
  g := g
  Δ := 1 / (4 * ((tableCount W (bits (Fintype.card I) g) : ℚ) + 1))
  hd := Fintype.card_pos
  hg := hg
  hΔ := by positivity

theorem fromWords_fits (W : I → Word G) (g : ℚ) (hg : 0 < g) :
    (fromWords W g hg).Fits W := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro b c s r h
  have hh := grid_spacing b c s r h
  unfold denominator Color at hh
  rw [count_tables] at hh
  have hg' : (fromWords W g hg).Δ ≤ |rep b s - rep c r| := hh
  exact_mod_cast hg'

theorem search_test (a : Plan) {H : ℕ} (M : a.Code H) :
    a.HashOK M ↔ QGapHash.certificate a.u (γ a.x) M < (a.v H)^2 := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have hu := a.pair.2.1.trans a.pair.2.2.1
  have hu' : (a.u:ℝ) < 1 := a.pair.2.2.2.1.trans (by norm_num)
  have he := (QGapHash.block_bound hu hu' (γ a.x) M).trans_lt h
  have hv : 0 < a.v H := QGapHash.bound_pos ..
  nlinarith only [hv,he]

#print axioms fromWords_fits
#print axioms search_test
end QGap.Small.Plan
