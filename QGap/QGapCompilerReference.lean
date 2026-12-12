import QGapCompilerPower
import QGapCompilerQ19

/-! Matching the two definitions of coherent information. The finite
capacity formulas use a pure reference-input matrix and the compiler
uses a free purifying register F. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler
set_option synthInstance.maxSize 2048

section Inputs
variable {N X K P L : Type*} [Fintype N] [DecidableEq N] [Fintype X]
    [Fintype K] [Fintype P] [Fintype L] {d : ℕ} [NeZero d]

def packLetter (N X K : Type*) (d : ℕ) :
    ((N → K) × (N → X) × (N → ZMod d)) ≃ (N → Letter X K d) where
  toFun t i := (t.2.1 i,t.2.2 i,t.1 i)
  invFun x := (fun i => (x i).2.2,fun i => (x i).1,fun i => (x i).2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def liftInput (F : Input N X K P d) (e : L ≃ P)
    (p : L) (a : N → Letter X K d) :=
  F (fun i => (a i).1) (fun i => (a i).2.1) (fun i => (a i).2.2,e p)

def purify (F : Input N X K P d) (e : L ≃ P) :
    Square (L × (N → Letter X K d)) :=
  Matrix.of fun i j => liftInput F e i.1 i.2 * star (liftInput F e j.1 j.2)

lemma purify_trace (F : Input N X K P d) (e : L ≃ P) :
    (purify F e).trace = (↑(∑ a, hs (F a)) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, purify, Matrix.of_apply,
    hs, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, Complex.star_def]
  rw [sum_comm, ← Equiv.sum_comp (packLetter N X K d), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    Equiv.sum_comp e (fun p => F x j (k,p) * conj (F x j (k,p)))

lemma purify_density (F : Input N X K P d) (e : L ≃ P) (hf : ∑ a, hs (F a) = 1) :
    Density (purify F e) ∧ Pure (purify F e) := by
  let u := fun i : L × (N → Letter X K d) => liftInput F e i.1 i.2
  let V : Matrix (L × (N → Letter X K d)) Unit ℂ := Matrix.of fun i _ => u i
  have h : purify F e = V * Vᴴ := by
    ext i j
    simp only [Matrix.mul_apply, V, u, Matrix.of_apply, Matrix.conjTranspose_apply,
      Fintype.sum_unique, purify]
  refine ⟨⟨?_,?_⟩,u,fun _ _ => rfl⟩
  · rw [h]
    exact posSemidef_self_mul_conjTranspose _
  · rw [purify_trace, hf, Complex.ofReal_one]

omit [Fintype P] in
lemma pure_cover {M : Square (L × (N → Letter X K d))} (hm : Density M) (hp : Pure M) :
    ∃ F : Input N X K L d, ∑ a, hs (F a) = 1 ∧ purify F (Equiv.refl L) = M := by
  obtain ⟨u,hu⟩ := hp
  let F : Input N X K L d := fun a => Matrix.of fun j t =>
    u (t.2,packLetter N X K d (t.1,a,j))
  have he : purify F (Equiv.refl L) = M := by
    ext i j
    exact (hu i j).symm
  refine ⟨F,Complex.ofReal_inj.mp ?_,he⟩
  rw [← purify_trace F (Equiv.refl _), he, hm.total, Complex.ofReal_one]

end Inputs

section Kraus
variable {N X K P L R O E B Y : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [Fintype K] [Fintype P] [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype Y] [DecidableEq Y] {d : ℕ} [NeZero d]
    (g : Dilation (Letter X K d) R O E B (ZMod d) Y)
    (F : Input N X K P d) (e : L ≃ P)

def reshaped : Matrix (L × (N → Receiver R O B (ZMod d) Y)) (N → Complement R O E) ℂ :=
  Matrix.of fun i j => fullAmp g F i.2 j (e i.1)

def amplitudes (b : N → Receiver R O B (ZMod d) Y)
    (s : N → Complement R O E) (x : N → Letter X K d) :=
  ∏ i, kraus g (x i,b i) (s i)

omit [Fintype P] [Fintype L] [DecidableEq L]
    [Fintype R] [Fintype O] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E] [Fintype Y] [DecidableEq Y] in
lemma amp_sum (b : N → Receiver R O B (ZMod d) Y)
    (s : N → Complement R O E) (l : L) :
    fullAmp g F b s (e l) =
      ∑ x, amplitudes g b s x * liftInput F e l x := by
  rw [← Equiv.sum_comp (packLetter N X K d)]
  simp only [Fintype.sum_prod_type]
  rfl

omit [Fintype K] [Fintype X] [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
    [DecidableEq E] [NeZero d] in
lemma amp_choi (b c : N → Receiver R O B (ZMod d) Y) (x y : N → Letter X K d) :
    stack (fun _ => choi g) (x,b) (y,c) =
      ∑ s, amplitudes g b s x * star (amplitudes g c s y) := by
  simp only [stack, Matrix.of_apply, choi, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.prod_sum, amplitudes, star_prod, prod_mul_distrib]

omit [Fintype P] [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] [DecidableEq E] in
theorem act_choi :
    act (stack (fun _ => choi g)) (purify F e) = reshaped g F e * (reshaped g F e)ᴴ := by
  ext i j
  rw [act, Matrix.of_apply, Matrix.mul_apply]
  simp only [reshaped, Matrix.of_apply, Matrix.conjTranspose_apply, amp_sum,
    star_sum, star_mul, purify, amp_choi]
  conv_rhs => enter [2,s]; rw [sum_mul_sum]
  conv_rhs => rw [sum_comm]; enter [2,x]; rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq L] [DecidableEq E] in
lemma reference_bob :
    vn (discard (reshaped g F e * (reshaped g F e)ᴴ)) =
      vn (fullBob g F * (fullBob g F)ᴴ) := by
  let P := fullBob g F * (fullBob g F)ᴴ
  let t : (Unit × (N → Receiver R O B (ZMod d) Y)) ≃ (N → Receiver R O B (ZMod d) Y) :=
    { toFun := Prod.snd, invFun := fun b => ((),b), left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  have h : discard (reshaped g F e * (reshaped g F e)ᴴ) = P.submatrix t t := by
    ext i j
    simp only [P, discard, reshaped, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, fullBob, Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    exact Equiv.sum_comp e (fun p => fullAmp g F (t i) s p * star (fullAmp g F (t j) s p))
  rw [h]
  exact QGapFee.vn_reindex t.symm P (posSemidef_self_mul_conjTranspose _)

lemma reference_eve :
    vn (reshaped g F e * (reshaped g F e)ᴴ) =
      vn (fullEve g F * (fullEve g F)ᴴ) := by
  let P := reshaped g F e
  let Q := fullEve g F
  have h : Pᴴ * P = (Q * Qᴴ)ᵀ := by
    ext i j
    simp only [P, Q, reshaped, fullEve, Matrix.transpose_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp e]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have h1 := (posSemidef_conjTranspose_mul_self P).isHermitian
  change vn (P * Pᴴ) = vn (Q * Qᴴ)
  rw [QGapFee.vn_swap P Pᴴ (gram_hermitian _) h1, QGapFee.vn_roots _ h1,
    QGapFee.vn_roots _ (gram_hermitian Q), h, Matrix.charpoly_transpose]

/-- Pure-state formula with the actual Choi used in q19, with no
assumption about the number of flags or the purification dimension. -/
theorem coherent_reference :
    referenceInfo (choi g) (purify F e) = coherent g F := by
  unfold referenceInfo coherent
  dsimp only
  rw [act_choi, reference_bob, reference_eve]

end Kraus
#print axioms act_choi
#print axioms pure_cover
#print axioms coherent_reference
end QGapCompiler
