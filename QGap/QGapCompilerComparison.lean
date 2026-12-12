import QGapCompilerReference

/-! Direct proof of equation (3) for the same finite-block expression
as in Q19. The compiler theorem supplies every parameter before n.
Both optimizations are suprema without assumptions of attainment. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler
attribute [local instance] outcomeDecidableEq
set_option synthInstance.maxSize 4096

section Scores
variable {X B E : Type*} [Fintype X] [Nonempty X] [Fintype B] [DecidableEq B]
    [Nonempty B] [Fintype E] [DecidableEq E]

abbrev Laws (X : Type*) [Fintype X] (n : ℕ) :=
  {p : (Fin n → X) → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

instance laws_nonempty (n : ℕ) : Nonempty (Laws X n) :=
  ⟨⟨uniform, uniform_nonneg, uniform_total _⟩⟩

def opt (xi : X → Matrix B B ℂ) (zeta : X → Matrix E E ℂ) (n : ℕ) :=
  ⨆ p : Laws X n, bits (ideal p.val xi zeta)

omit [Nonempty X] [Nonempty B] in
lemma mixed_density {xi : X → Matrix B B ℂ} (hxi : States xi)
    {n : ℕ} (p : Laws X n) : Density (mixture p.val xi) := by
  have hs : (fun a => rootFactor (xi a) * (rootFactor (xi a))ᴴ) = xi :=
    funext fun a => rootFactor_gram (hxi a).1
  have hp := mixture_pos p.property.1 (fun a => rootFactor (xi a))
  have ht := mixture_trace p.property.2 hxi.norm
  rw [hs] at hp ht
  exact ⟨hp,ht⟩

omit [Nonempty X] in
lemma opt_bounded {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta) (n : ℕ) :
    BddAbove (Set.range (fun p : Laws X n => bits (ideal p.val xi zeta))) := by
  refine ⟨bits (Real.log (Fintype.card (Fin n → B))),?_⟩
  rintro _ ⟨p,rfl⟩
  exact bits_mono ((sub_le_self _ (mixed_density hzeta p).entropy_nn).trans
    (mixed_density hxi p).entropy_dim)

end Scores

section Both
universe ux uk
variable {X : Type ux} {K : Type uk} {A B E Y J : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {d : ℕ} [NeZero d]
    {f : (E × B) × K ≃ Y × J} {c : X → A}
    {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    {b r : ℕ}

lemma valid_channel {A B : Type*} [DecidableEq A] [Fintype A] [Fintype B]
    {J : Choi A B} (h : Valid J) : Channel J := ⟨h.1,h.2.2⟩

omit [Nonempty E] [Nonempty Y] [Nonempty J] in
theorem Compiles.upper (h : Compiles.{0,max ux uk} d f c xi zeta b r)
    (hxi : States xi) (hzeta : States zeta) (n : ℕ) :
    a (choi (compiledCell d f c xi zeta)) n ≤
      opt xi zeta n + (n:ℝ) * ((b:ℝ) + (r:ℝ)⁻¹) := by
  refine ciSup_le fun M => ?_
  obtain ⟨F,hf,he⟩ := pure_cover M.property.1 M.property.2
  obtain ⟨hp,hb⟩ := (h.2 (Fin n)).1 _ F hf
  rw [← he, coherent_reference, coherent_eq]
  rw [Fintype.card_fin] at hb
  exact hb.trans (add_le_add (le_ciSup (opt_bounded hxi hzeta n)
    (⟨_,hp,hf⟩ : Laws X n)) le_rfl)

omit [Nonempty E] [Nonempty K] in
theorem Compiles.lower (h : Compiles.{0,max ux uk} d f c xi zeta b r)
    (n : ℕ) :
    opt xi zeta n + (n:ℝ) * ((b:ℝ) - (r:ℝ)⁻¹) ≤
      a (choi (compiledCell d f c xi zeta)) n := by
  rw [← le_sub_iff_add_le]
  apply ciSup_le
  intro p
  obtain ⟨ht,hl⟩ := (h.2 (Fin n)).2 p.val p.property.1 p.property.2
  rw [Fintype.card_fin] at hl
  rw [le_sub_iff_add_le]
  let e := (packLetter (Fin n) X K d).symm
  let M : Inputs n (Letter X K d) := ⟨_,purify_density _ e ht⟩
  have hh := le_ciSup (test_bounded (valid_channel h.1) n) M
  change referenceInfo _ (purify _ e) ≤ _ at hh
  rw [coherent_reference,coherent_eq] at hh
  exact hl.trans hh

omit [Nonempty E] in
theorem Compiles.rate (h : Compiles.{0,max ux uk} d f c xi zeta b r)
    (hxi : States xi) (hzeta : States zeta) (n : ℕ) (hn : 0 < n) :
    |a (choi (compiledCell d f c xi zeta)) n / n - b - opt xi zeta n / n| ≤ (r:ℝ)⁻¹ := by
  have hl := h.lower n
  have hu := h.upper hxi hzeta n
  have hn' : 0 < (n:ℝ) := by positivity
  rw [abs_le]
  constructor
  · field_simp
    rw [div_eq_mul_inv]
    linarith only [hl]
  · field_simp
    rw [div_eq_mul_inv]
    linarith only [hu]

end Both

section Theorem
universe ux
variable {X : Type ux} {B E : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] [Nonempty E]

/-- Equation (3), with a single fixed algebraic Choi matrix and the
same optimized finite-block quantity a as in the continuity bound. -/
theorem eq3 {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta) (r : ℕ) (hr : 0 < r) :
    let m := Fintype.card X
    let h := Fintype.card (E × B)
    let e := Fintype.card E * m
    let q := width m e h r
    let J := choi (compiledCell (dimZ q) (grid (E × B) q) (numbering X) xi zeta)
    Valid J ∧ ∀ n : ℕ, 0 < n →
      |a J n / n - offset q (h*q) - opt xi zeta n / n| ≤ (r:ℝ)⁻¹ := by
  intro m h e q J
  let : NeZero q := NeZero.of_pos (lt_of_lt_of_le (by decide : 0 < 2) (width_two _ _ _ _))
  have hc := compiler.{ux,_,_,0,ux} hxi hzeta r hr
  exact ⟨hc.1, hc.rate hxi hzeta⟩

#print axioms eq3
end Theorem
#print axioms Compiles.upper
#print axioms Compiles.lower
end QGapCompiler
