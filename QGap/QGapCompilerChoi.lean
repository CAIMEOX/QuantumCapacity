import QGapCompilerAlgebraic

/-! A finite algebraic Choi matrix, with the usual unnormalized input
half. Both copies of each flag, including the measured label, are
included in the single-use dilation. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section Choi
variable {D R O E B Z Y : Type*} [Fintype R] [DecidableEq R]
    [Fintype O] [DecidableEq O] [Fintype E] [Fintype B] [Fintype Z] [Fintype Y]
    [Fintype D] [DecidableEq D]

abbrev Dilation (D R O E B Z Y : Type*) := R → O → E → B → Z → Y → D → ℂ
abbrev Receiver (R O B Z Y : Type*) := R × Z × B × O × Y
abbrev Complement (R O E : Type*) := R × O × E

def kraus (g : Dilation D R O E B Z Y) :
    Matrix (D × Receiver R O B Z Y) (Complement R O E) ℂ :=
  Matrix.of fun i j =>
    if i.2.1 = j.1 ∧ i.2.2.2.2.1 = j.2.1 then
      g i.2.1 i.2.2.2.2.1 j.2.2 i.2.2.2.1 i.2.2.1 i.2.2.2.2.2 i.1 else 0

def choi (g : Dilation D R O E B Z Y) := kraus g * (kraus g)ᴴ

def Valid {D B : Type*} [Fintype D] [DecidableEq D] [Fintype B]
    (J : Matrix (D × B) (D × B) ℂ) :=
  J.PosSemidef ∧ algebraic J ∧
    ∀ x x', ∑ b, J (x,b) (x',b) = if x = x' then 1 else 0

omit [Fintype B] [Fintype Z] [Fintype Y] [Fintype D] [DecidableEq D] in
lemma choi_entry (g : Dilation D R O E B Z Y) (x x' : D)
    (r : R) (z : Z) (b : B) (o : O) (y : Y) :
    choi g (x,(r,z,b,o,y)) (x',(r,z,b,o,y)) =
      ∑ e, g r o e b z y x * conj (g r o e b z y x') := by
  rw [choi, Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single r]
  · rw [Fintype.sum_prod_type, sum_eq_single o]
    · simp [kraus]
    · intro v _ hv
      simp [kraus, Ne.symm hv]
    · simp
  · intro s _ hs
    simp [kraus, Ne.symm hs]
  · simp

theorem valid_of_cell (g : Dilation D R O E B Z Y)
    (ha : ∀ r o e b z y x, IsAlgebraic ℚ (g r o e b z y x))
    (hi : ∀ x x', ∑ r, ∑ z, ∑ e, ∑ b, ∑ o, ∑ y,
      conj (g r o e b z y x) * g r o e b z y x' = if x = x' then 1 else 0) :
    Valid (choi g) := by
  have hk : algebraic (kraus g) := by
    intro i j
    rw [kraus, Matrix.of_apply]
    split
    · exact ha _ _ _ _ _ _ _
    · exact isAlgebraic_zero
  refine ⟨posSemidef_self_mul_conjTranspose _,?_,?_⟩
  · intro i j
    rw [choi, Matrix.mul_apply]
    exact alg_sum fun k => (hk i k).mul (alg_conj (hk j k))
  · intro x x'
    simp only [Fintype.sum_prod_type, choi_entry]
    have ht := hi x' x
    rw [show (if x' = x then (1 : ℂ) else 0) = (if x = x' then 1 else 0) by simp [eq_comm]] at ht
    rw [← ht]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    conv_lhs => enter [2,b,2,o]; rw [sum_comm]
    conv_lhs => enter [2,b]; rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

end Choi

attribute [local instance] outcomeDecidableEq
set_option synthInstance.maxSize 2048

section Compiled
variable {X A B E K Y J : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype J] [DecidableEq J] [Nonempty J]

def compiledCell (d : ℕ) [NeZero d] (f : (E × B) × K ≃ Y × J) (c : X → A)
    (xi : X → Matrix B B ℂ) (zeta : X → Matrix E E ℂ) :
    Dilation (Letter X K d) (Table X d) (QGapDesign.Outcome ((E × B) × K) J)
      (E × A) (B × A) (ZMod d) Y :=
  cell QGapDesign.weight (QGapDesign.rows f) (Fintype.card J)
    (site c (fun a => rootFactor (xi a)) (fun a => rootFactor (zeta a)))

def States {X S : Type*} [Fintype S] (xi : X → Matrix S S ℂ) :=
  ∀ a, (xi a).PosSemidef ∧ (xi a).trace = 1 ∧ algebraic (xi a)

omit [Fintype X] [DecidableEq X] in
lemma States.norm {xi : X → Matrix B B ℂ} (h : States xi) :
    Normalized (fun a => rootFactor (xi a)) := by
  intro a
  rw [rootFactor_gram (h a).1, (h a).2.1]

omit [Fintype X] [DecidableEq X] in
lemma States.alg {xi : X → Matrix B B ℂ} (h : States xi) :
    ∀ a, algebraic (rootFactor (xi a)) :=
  fun a => rootFactor_alg (h a).1 (h a).2.2

omit [Nonempty Y] in
/-- The compiled algebraic CPTP channel is fixed before the block length,
letter distribution, and quantum input. -/
theorem compiled_valid (d : ℕ) [NeZero d] (f : (E × B) × K ≃ Y × J)
    (c : X → A) (hc : Function.Injective c)
    {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta) :
    Valid (choi (compiledCell d f c xi zeta)) := by
  refine valid_of_cell _ ?_ ?_
  · exact alg_cell f (alg_site c hxi.alg hzeta.alg)
  · exact cell_isometry (fun _ => by unfold QGapDesign.weight; positivity)
      (by positivity) (QGapDesign.first f) _ (site_orth c hc hxi.norm hzeta.norm)

#print axioms compiled_valid
end Compiled
end QGapCompiler
