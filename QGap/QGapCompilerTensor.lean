import QGapCompilerCell

/-! The full input is arbitrary. For a fixed pair of matching flags,
the output amplitude is the contraction of F against a tensor product
of the single-use cells. Orthogonality of the copies gives exactly the
direct sums used in info. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

attribute [local instance] outcomeDecidableEq
set_option synthInstance.maxSize 2048

section Tables
variable {N X : Type*} [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X]
    {d : ℕ} [NeZero d]

def tablesEquiv (N X : Type*) (d : ℕ) : Tables N X d ≃ (N → Table X d) where
  toFun r i := (r.1 i, fun x => r.2 (i,x))
  invFun t := (fun i => (t i).1, fun ix => (t ix.1).2 ix.2)
  left_inv _ := rfl
  right_inv _ := rfl

def tableProduct (r : Tables N X d) := ∏ i, tableAmp (tablesEquiv N X d r i)

lemma table_product_sq (r : Tables N X d) :
    tableProduct r * conj (tableProduct r) = (uniform r : ℂ) := by
  rw [mul_comm, tableProduct, map_prod, ← prod_mul_distrib]
  simp only [tableAmp_sq, uniform, prod_const, card_univ, Complex.ofReal_inv,
    Complex.ofReal_natCast, Fintype.card_congr (tablesEquiv N X d), Fintype.card_fun,
    Nat.cast_pow, Complex.ofReal_pow, inv_pow]

omit [Fintype X] [DecidableEq N] [DecidableEq X] in
lemma channelU_product (r : Tables N X d) (x : N → X) (z j : N → ZMod d) :
    ∏ i, channelU (tablesEquiv N X d r i) (x i) (z i) (j i) =
      ph r.2 x * applied r.1 x z j := by
  simp only [channelU, prod_mul_distrib]
  rfl

end Tables

section Tensor
variable {N X A B E K P O Y : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    [Fintype P] [DecidableEq P] [Fintype O] [DecidableEq O]
    [Fintype Y] [DecidableEq Y] {d : ℕ} [NeZero d]
    (w : O → ℝ) (W : O → Y → (E × B) × K → ℂ) (L : ℝ)
    (c : X → A) (U : X → Matrix B B ℂ) (V : X → Matrix E E ℂ)

omit [DecidableEq B] [DecidableEq E] [Fintype K] [DecidableEq K] [Fintype O]
    [Fintype Y] [DecidableEq Y] in
lemma cell_product (r : Tables N X d) (o : N → O)
    (e : (N → E) × (N → A)) (b : (N → B) × (N → A)) (z : N → ZMod d) (y : N → Y)
    (k : N → K) (x : N → X) (j : N → ZMod d) :
    ∏ i, cell w W L (site c U V) (tablesEquiv N X d r i) (o i) (e.1 i,e.2 i)
          (b.1 i,b.2 i) (z i) (y i) (x i,j i,k i) =
      tableProduct r * ((∑ h, QGapDesign.copies w W L o y o (fun i => (h i,k i)) *
        signals N c U V x e (b,h)) * (ph r.2 x * applied r.1 x z j)) := by
  simp only [cell, branch, prod_mul_distrib, channelU_product, tableProduct]
  congr 2
  unfold filtered
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_mul_distrib, signals_product]
  rfl

/-- Amplitude from an n-fold tensor power, with the full arbitrary
purifying register p kept. Both copies of the flags must agree. -/
def network (F : Input N X K P d) (r : Tables N X d) (o : N → O)
    (e : (N → E) × (N → A)) (b : (N → B) × (N → A)) (z : N → ZMod d)
    (y : N → Y) (p : P) : ℂ :=
  ∑ k : N → K, ∑ x : N → X, ∑ j : N → ZMod d,
    (∏ i, cell w W L (site c U V) (tablesEquiv N X d r i) (o i) (e.1 i,e.2 i)
          (b.1 i,b.2 i) (z i) (y i) (x i,j i,k i)) * F x j (k,p)

omit [Fintype O] [Fintype Y] [DecidableEq Y] in
theorem network_eve (F : Input N X K P d) (r : Tables N X d) (o : N → O)
    (e : (N → E) × (N → A)) (b : (N → B) × (N → A)) (z : N → ZMod d)
    (y : N → Y) (p : P) :
    network w W L c U V F r o e b z y p =
      tableProduct r * tracedAmp w W L (toEve (signals N c U V) F r) o e (y,(b,z),p) := by
  simp only [network, cell_product, tracedAmp, retainedAmp, Matrix.of_apply]
  conv_rhs => arg 2; rw [← Equiv.sum_comp (packHK N (E × B) K), Fintype.sum_prod_type, sum_comm]
  simp only [packHK, Equiv.coe_fn_mk, toEve, amplitude, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, amp_entry, Matrix.mul_apply, mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype O] [Fintype Y] [DecidableEq Y] in
theorem network_bob (F : Input N X K P d) (r : Tables N X d) (o : N → O)
    (e : (N → E) × (N → A)) (b : (N → B) × (N → A)) (z : N → ZMod d)
    (y : N → Y) (p : P) :
    network w W L c U V F r o e b z y p =
      tableProduct r * retainedAmp w W L (toBob (signals N c U V) F r) o ((b,z),y) (e,p) := by
  rw [network_eve, joint_output w W L (same_joint _ _ _)]

end Tensor

section Scale
variable {T Z R O : Type*} [Fintype T] [Fintype R] [DecidableEq R]
    [DecidableEq O]

lemma scaled_gram (M : R → O → Matrix Z T ℂ) (v : R → ℂ)
    (hv : ∀ r, v r * conj (v r) = (uniform r : ℂ)) :
    flagged (fun r o => M r o * (M r o)ᴴ) =
      blockDiagonal fun ro : R × O =>
        (v ro.1 • M ro.1 ro.2) * (v ro.1 • M ro.1 ro.2)ᴴ := by
  unfold flagged
  refine congrArg blockDiagonal (funext fun ro => ?_)
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, hv]

end Scale

section Physical
variable {N X A B E K P O Y J : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    [Fintype P] [DecidableEq P] [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
    [Fintype Y] [DecidableEq Y] {d : ℕ} [NeZero d]
    (w : O → ℝ) (W : O → Y → (E × B) × K → ℂ) (L : ℝ)
    (c : X → A) (U : X → Matrix B B ℂ) (V : X → Matrix E E ℂ)

abbrev Tagged (N S A : Type*) := (N → S) × (N → A)
abbrev BobSide (N B A Y : Type*) (d : ℕ) := (Tagged N B A × (N → ZMod d)) × (N → Y)

def bobNetwork (F : Input N X K P d) (r : Tables N X d) (o : N → O) :
    Matrix (BobSide N B A Y d) (Tagged N E A × P) ℂ :=
  Matrix.of fun i j => network w W L c U V F r o j.1 i.1.1 i.1.2 i.2 j.2

def eveNetwork (F : Input N X K P d) (r : Tables N X d) (o : N → O) :
    Matrix (Tagged N E A) ((N → Y) × (Tagged N B A × (N → ZMod d)) × P) ℂ :=
  Matrix.of fun i j => network w W L c U V F r o i j.2.1.1 j.2.1.2 j.1 j.2.2

/-- The block state obtained from the actual tensor product of cells.
The index ro labels the two correlated classical flags. -/
def output {R O Z T : Type*} [DecidableEq R] [DecidableEq O] [Fintype T]
    (G : R → O → Matrix Z T ℂ) :=
  blockDiagonal fun ro : R × O => G ro.1 ro.2 * (G ro.1 ro.2)ᴴ

theorem eve_density (f : (E × B) × K ≃ Y × J) (F : Input N X K P d) :
    flagged (eveBlocks f (signals N c U V) F) =
      output (eveNetwork QGapDesign.weight (QGapDesign.rows f) (Fintype.card J) c U V F) := by
  unfold eveBlocks forget output
  rw [scaled_gram _ _ table_product_sq]
  refine congrArg blockDiagonal (funext fun ro => ?_)
  have eq : tableProduct ro.1 • tracedAmp QGapDesign.weight (QGapDesign.rows f)
      (Fintype.card J) (toEve (signals N c U V) F ro.1) ro.2 =
      eveNetwork QGapDesign.weight (QGapDesign.rows f) (Fintype.card J) c U V F ro.1 ro.2 := by
    ext e t
    exact (network_eve _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  rw [eq]

omit [Fintype Y] in
theorem bob_density (f : (E × B) × K ≃ Y × J) (F : Input N X K P d) :
    flagged (bobBlocks f (signals N c U V) F) =
      output (bobNetwork QGapDesign.weight (QGapDesign.rows f) (Fintype.card J) c U V F) := by
  unfold bobBlocks retain output
  rw [scaled_gram _ _ table_product_sq]
  refine congrArg blockDiagonal (funext fun ro => ?_)
  have eq : tableProduct ro.1 • retainedAmp QGapDesign.weight (QGapDesign.rows f)
      (Fintype.card J) (toBob (signals N c U V) F ro.1) ro.2 =
      bobNetwork QGapDesign.weight (QGapDesign.rows f) (Fintype.card J) c U V F ro.1 ro.2 := by
    ext i j
    exact (network_bob _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  rw [eq]

/-- The complete entropy difference of the two complementary outputs
of the n-fold tensor product. The tensor entries are single-use cells,
with no dependence on the unknown block size. -/
theorem info_cells (f : (E × B) × K ≃ Y × J) (F : Input N X K P d) :
    info f (signals N c U V) F =
      vn (output (bobNetwork QGapDesign.weight (QGapDesign.rows f) (Fintype.card J) c U V F)) -
      vn (output (eveNetwork QGapDesign.weight (QGapDesign.rows f) (Fintype.card J) c U V F)) := by
  rw [info, bob_density, eve_density]

end Physical
#print axioms info_cells
#print axioms cell_product
#print axioms network_eve
#print axioms network_bob
end QGapCompiler
