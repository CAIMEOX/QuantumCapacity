import QGapCompilerFinal
import QGapCompilerSpectral

/-! Tensor powers from the Kraus entries of the actual Choi matrix.
All output labels are independent summation indices in these formulas
until equality of their two copies is derived from the cell. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section Regroup
variable {A B U V R O : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [Fintype U] [DecidableEq U] [Fintype V]
    [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]

lemma regroup_gram (M : Matrix A B ℂ) (G : R → O → Matrix U V ℂ)
    (ea : U × (R × O) ≃ A) (eb : V × (R × O) ≃ B)
    (he : ∀ i r o j s t, M (ea (i,r,o)) (eb (j,s,t)) =
      if (r,o) = (s,t) then G r o i j else 0) :
    vn (M * Mᴴ) = vn (output G) := by
  let W := blockDiagonal (fun ro : R × O => G ro.1 ro.2)
  have h : output G = W * Wᴴ := by
    unfold W output
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have h' (i : U × (R × O)) (j : V × (R × O)) : M (ea i) (eb j) = W i j :=
    he i.1 i.2.1 i.2.2 j.1 j.2.1 j.2.2
  rw [h]
  apply vn_reindex _ _ (gram_hermitian _) (gram_hermitian _) ea
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp eb]
  simp only [Matrix.conjTranspose_apply, h']

end Regroup

section Raw
variable {N X K P R O E B Y : Type*} [Fintype N] [DecidableEq N] [Fintype X]
    [DecidableEq R] [DecidableEq O] [Fintype K] {d : ℕ} [NeZero d]

/-- No restriction on the two output strings is built into this
definition. At each site use precisely the Kraus tensor of choi. -/
def fullAmp (g : Dilation (Letter X K d) R O E B (ZMod d) Y)
    (F : Input N X K P d) (b : N → Receiver R O B (ZMod d) Y)
    (e : N → Complement R O E) (p : P) :=
  ∑ k : N → K, ∑ x : N → X, ∑ j : N → ZMod d,
    (∏ i, kraus g ((x i,j i,k i),b i) (e i)) * F x j (k,p)

def fullBob (g : Dilation (Letter X K d) R O E B (ZMod d) Y)
    (F : Input N X K P d) :
    Matrix (N → Receiver R O B (ZMod d) Y) ((N → Complement R O E) × P) ℂ :=
  Matrix.of fun i j => fullAmp g F i j.1 j.2

def fullEve (g : Dilation (Letter X K d) R O E B (ZMod d) Y)
    (F : Input N X K P d) :
    Matrix (N → Complement R O E) ((N → Receiver R O B (ZMod d) Y) × P) ℂ :=
  Matrix.of fun i j => fullAmp g F j.1 i j.2

variable [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype O] [Fintype R]
    [Fintype Y] [DecidableEq Y] [Fintype P]

def coherent (g : Dilation (Letter X K d) R O E B (ZMod d) Y)
    (F : Input N X K P d) :=
  bits (vn (fullBob g F * (fullBob g F)ᴴ) - vn (fullEve g F * (fullEve g F)ᴴ))

end Raw

section Indices
abbrev Flag (N X O : Type*) (d : ℕ) := Tables N X d × (N → O)

def bobIndex (N X O B A Y : Type*) (d : ℕ) :
    BobSide N B A Y d × Flag N X O d ≃
      (N → Receiver (Table X d) O (B × A) (ZMod d) Y) where
  toFun b i := (tablesEquiv N X d b.2.1 i,b.1.1.2 i,
    (b.1.1.1.1 i,b.1.1.1.2 i),b.2.2 i,b.1.2 i)
  invFun v := ((((fun i => (v i).2.2.1.1, fun i => (v i).2.2.1.2),
    fun i => (v i).2.1),fun i => (v i).2.2.2.2),
      (tablesEquiv N X d).symm (fun i => (v i).1), fun i => (v i).2.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def eveIndex (N X O E A : Type*) (d : ℕ) :
    Tagged N E A × Flag N X O d ≃
      (N → Complement (Table X d) O (E × A)) where
  toFun e i := (tablesEquiv N X d e.2.1 i,e.2.2 i,(e.1.1 i,e.1.2 i))
  invFun v := ((fun i => (v i).2.2.1,fun i => (v i).2.2.2),
    (tablesEquiv N X d).symm (fun i => (v i).1),fun i => (v i).2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def eveColumn (N X O E A P : Type*) (d : ℕ) :
    (Tagged N E A × P) × Flag N X O d ≃
      (N → Complement (Table X d) O (E × A)) × P where
  toFun t := (eveIndex N X O E A d (t.1.1,t.2),t.1.2)
  invFun t := ((((eveIndex N X O E A d).symm t.1).1,t.2),
    ((eveIndex N X O E A d).symm t.1).2)
  left_inv _ := rfl
  right_inv _ := rfl

def bobColumn (N X O B A Y P : Type*) (d : ℕ) :
    ((N → Y) × (Tagged N B A × (N → ZMod d)) × P) × Flag N X O d ≃
      (N → Receiver (Table X d) O (B × A) (ZMod d) Y) × P where
  toFun t := (bobIndex N X O B A Y d ((t.1.2.1,t.1.1),t.2),t.1.2.2)
  invFun t := ((((bobIndex N X O B A Y d).symm t.1).1.2,
    ((bobIndex N X O B A Y d).symm t.1).1.1,t.2),((bobIndex N X O B A Y d).symm t.1).2)
  left_inv _ := rfl
  right_inv _ := rfl

end Indices

attribute [local instance] outcomeDecidableEq
set_option synthInstance.maxSize 2048

section Exact
variable {N X A B E K P O Y J : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    [Fintype P] [DecidableEq P] [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
    [Fintype Y] [DecidableEq Y] {d : ℕ} [NeZero d]

omit [DecidableEq B] [DecidableEq E] [DecidableEq K] [Fintype P] [DecidableEq P]
    [Fintype O] [Fintype Y] [DecidableEq Y] in
lemma full_match (w : O → ℝ) (W : O → Y → (E × B) × K → ℂ) (L : ℝ)
    (c : X → A) (U : X → Matrix B B ℂ) (V : X → Matrix E E ℂ)
    (F : Input N X K P d) (p : P) (r s : Tables N X d) (o t : N → O)
    (b : BobSide N B A Y d) (e : Tagged N E A) :
    fullAmp (cell w W L (site c U V)) F (bobIndex N X O B A Y d (b,r,o))
      (eveIndex N X O E A d (e,s,t)) p =
      if (r,o) = (s,t) then network w W L c U V F r o e b.1.1 b.1.2 b.2 p else 0 := by
  have h : (∀ i, (bobIndex N X O B A Y d (b,r,o) i).1 =
      (eveIndex N X O E A d (e,s,t) i).1 ∧
      (bobIndex N X O B A Y d (b,r,o) i).2.2.2.1 =
      (eveIndex N X O E A d (e,s,t) i).2.1) ↔ (r,o) = (s,t) := by
    change (∀ i, tablesEquiv N X d r i = tablesEquiv N X d s i ∧ o i = t i) ↔
      (r,o) = (s,t)
    rw [forall_and, ← funext_iff, ← funext_iff, (tablesEquiv N X d).injective.eq_iff]
    exact ⟨fun a => Prod.ext a.1 a.2, Prod.mk.inj⟩
  simp only [fullAmp, kraus, Matrix.of_apply,
    prod_ite_zero, mem_univ, forall_const, h]
  by_cases he : (r,o) = (s,t)
  · rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    simp only [ite_true]
    rfl
  · simp only [ite_eq_right he, zero_mul, sum_const_zero]

omit [DecidableEq K] [DecidableEq P] in
theorem coherent_cell (w : O → ℝ) (W : O → Y → (E × B) × K → ℂ) (L : ℝ)
    (c : X → A) (U : X → Matrix B B ℂ) (V : X → Matrix E E ℂ)
    (F : Input N X K P d) :
    coherent (cell w W L (site c U V)) F =
      bits (vn (output (bobNetwork w W L c U V F)) -
        vn (output (eveNetwork w W L c U V F))) := by
  unfold coherent
  congr 2
  · apply regroup_gram _ _ (bobIndex N X O B A Y d) (eveColumn N X O E A P d)
    intro i r o j s t
    exact full_match w W L c U V F j.2 r s o t i j.1
  · apply regroup_gram _ _ (eveIndex N X O E A d) (bobColumn N X O B A Y P d)
    intro i r o j s t
    have he := full_match w W L c U V F j.2.2 s r t o (j.2.1,j.1) i
    by_cases h : (r,o) = (s,t)
    · rcases Prod.mk.inj h with ⟨rfl,rfl⟩
      exact he
    · rw [ite_eq_right (Ne.symm h)] at he
      rw [ite_eq_right h]
      exact he

omit [DecidableEq P] in
/-- Equality for every F, with the Kraus entries that define the
unnormalized Choi in compiled_valid. -/
theorem coherent_eq (f : (E × B) × K ≃ Y × J) (c : X → A)
    (xi : X → Matrix B B ℂ) (zeta : X → Matrix E E ℂ) (F : Input N X K P d) :
    coherent (compiledCell d f c xi zeta) F = physical f c xi zeta F :=
  coherent_cell _ _ _ _ _ _ _

end Exact
#print axioms full_match
#print axioms coherent_eq
end QGapCompiler
