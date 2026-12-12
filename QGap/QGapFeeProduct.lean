import QGapCompilerAll
import QGapFeeMask
import QGapFeeSpectral

/-!
# Actual letterwise implementation of the linear fee

The same shifted, charged family is used in every block. The cost
in bits is uniform over all input laws, with one bit per letter for
the sector and a separately specified approximation error.
-/
open Matrix Finset QGapCompiler
open scoped ComplexOrder Kronecker
noncomputable section
namespace QGapFee

section Single
variable {X B : Type*} [Fintype B] [DecidableEq B]

abbrev Charged (B : Type*) (M : ℕ) := B × Bool × Fine M
def mass (M : ℕ) (z : ℝ) (u : Bool × Fine M) := coin z u.1 * inside M u.1 u.2
def register (M : ℕ) (z : ℚ) :=
  diagonal fun u : Bool × Fine M => (mass M z u : ℂ)
def charged (xi : X → Matrix B B ℂ) (M : ℕ) (z : X → ℚ)
    (x : X) : Matrix (Charged B M) (Charged B M) ℂ :=
  xi x ⊗ₖ register M (z x)

lemma register_total (M : ℕ) (z : ℚ) : (register M z).trace = 1 := by
  rw [register,trace_diagonal,← Complex.ofReal_sum,Fintype.sum_prod_type]
  simp [mass,← mul_sum,inside_total,coin]

lemma register_pos (M : ℕ) (z : ℚ) (hz : (z:ℝ) ∈ Set.Icc 0 1) :
    (register M z).PosSemidef := by
  refine posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨?_,rfl⟩
  rw [Complex.ofReal_re,mass]
  apply mul_nonneg
  · unfold coin
    split
    · exact hz.1
    · exact sub_nonneg.mpr hz.2
  unfold inside
  split_ifs <;> positivity

lemma register_alg (M : ℕ) (z : ℚ) : algebraic (register M z) := by
  intro i j
  rw [register,Matrix.diagonal_apply]
  split
  · have h : ∃ r : ℚ, mass M z i = (r : ℝ) := by
      refine ⟨(if i.1 then z else 1-z) *
        (if i.1 then (2^M:ℚ)⁻¹ else if i.2.val = 0 then 1 else 0),?_⟩
      simp only [mass,coin,inside]
      split_ifs <;> push_cast <;> ring
    obtain ⟨r,he⟩ := h
    rw [he,Complex.ofReal_ratCast]
    exact isAlgebraic_ratCast ℚ r
  exact isAlgebraic_zero

omit [Fintype B] [DecidableEq B] in
lemma tensor_alg {C : Type*} {U : Matrix B B ℂ} {V : Matrix C C ℂ}
    (hu : algebraic U) (hv : algebraic V) : algebraic (U ⊗ₖ V) := by
  intro i j
  rw [Matrix.kronecker_apply]
  exact (hu _ _).mul (hv _ _)

lemma tensor_pos {C : Type*} [Fintype C] [DecidableEq C]
    {U : Matrix B B ℂ} {V : Matrix C C ℂ}
    (hu : U.PosSemidef) (hv : V.PosSemidef) : (U ⊗ₖ V).PosSemidef := by
  obtain ⟨R,hr⟩ := factor _ hu
  obtain ⟨S,hs⟩ := factor _ hv
  rw [hr,hs,mul_kronecker_mul,← conjTranspose_kronecker]
  exact posSemidef_self_mul_conjTranspose _

theorem charged_states {xi : X → Matrix B B ℂ} (hxi : States xi) (M : ℕ)
    (z : X → ℚ) (hz : ∀ x, (z x : ℝ) ∈ Set.Icc 0 1) : States (charged xi M z) := by
  intro x
  refine ⟨tensor_pos (hxi x).1 (register_pos _ _ (hz x)),?_,
    tensor_alg (hxi x).2.2 (register_alg _ _)⟩
  rw [charged,Matrix.trace_kronecker,(hxi x).2.1,register_total,one_mul]

end Single

section Words
variable {N X B E : Type*} [Fintype N] [DecidableEq N] [Fintype X]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

def layout (N B : Type*) (M : ℕ) :
    (N → Charged B M) ≃ (N → B) × (N → Bool) × (N → Fine M) where
  toFun x := (fun i => (x i).1, fun i => (x i).2.1, fun i => (x i).2.2)
  invFun y i := (y.1 i,y.2.1 i,y.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def pieces (p : (N → X) → ℝ) (xi : X → Matrix B B ℂ) (a : N → X) :=
  (p a : ℂ) • product xi a

omit [DecidableEq B] [Fintype B] in
lemma regroup (p : (N → X) → ℝ) (xi : X → Matrix B B ℂ) (M : ℕ) (z : X → ℚ) :
    reindex (layout N B M) (layout N B M) (mixture p (charged xi M z)) =
      output (pieces p xi) (fun a i => (z (a i):ℝ)) M := by
  rw [output_formula]
  ext ⟨u,b,r⟩ ⟨v,c,t⟩
  simp only [reindex_apply, Matrix.submatrix_apply, layout, Equiv.coe_fn_symm_mk,
    mixture, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pieces, product,
    Matrix.of_apply, charged, kronecker_apply,register,Matrix.diagonal_apply,
    prod_mul_distrib, mass]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_ite_zero]
  have he : (∀ i, (b i,r i) = (c i,t i)) ↔ (b,r) = (c,t) := by
    simp only [Prod.mk.injEq,forall_and,funext_iff]
  rw [if_congr he rfl rfl]
  split
  · simp only [Complex.ofReal_prod, Complex.ofReal_mul,prod_mul_distrib]
    ring
  simp

omit [DecidableEq B] [Fintype X] in
lemma product_pos {xi : X → Matrix B B ℂ} (hxi : States xi) (a : N → X) :
    (product xi a).PosSemidef := by
  classical
  let V := fun x => rootFactor (xi x)
  have eq : product V a * (product V a)ᴴ = product xi a := by
    rw [product_diag]
    exact congrArg (fun g => product g a) (funext fun x => rootFactor_gram (hxi x).1)
  rw [← eq]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq B] [Fintype X] in
lemma product_mass {xi : X → Matrix B B ℂ} (hxi : States xi) (a : N → X) :
    (product xi a).trace = 1 := by
  simp only [Matrix.trace,Matrix.diag_apply,product,Matrix.of_apply]
  rw [← Fintype.prod_sum (κ := fun _ : N => B) (fun i j => xi (a i) j j)]
  change (∏ i, (xi (a i)).trace) = 1
  simp only [fun i => (hxi (a i)).2.1,prod_const_one]

omit [DecidableEq B] [Fintype X] in
lemma pieces_pos {p : (N → X) → ℝ} (hp : ∀ a, 0 ≤ p a)
    {xi : X → Matrix B B ℂ} (hxi : States xi) (a : N → X) :
    (pieces p xi a).PosSemidef :=
  (product_pos hxi a).smul (Complex.nonneg_iff.mpr ⟨hp a,rfl⟩)

omit [DecidableEq B] [Fintype X] in
lemma pieces_mass (p : (N → X) → ℝ) {xi : X → Matrix B B ℂ} (hxi : States xi)
    (a : N → X) : (pieces p xi a).trace = (p a:ℂ) := by
  rw [pieces,Matrix.trace_smul, product_mass hxi,smul_eq_mul,mul_one]

theorem shifted {p : (N → X) → ℝ} (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a = 1)
    {xi : X → Matrix B B ℂ} (hxi : States xi) (zeta : X → Matrix E E ℂ)
    (M : ℕ) (z : X → ℚ) (hz : ∀ x, (z x : ℝ) ∈ Set.Icc 0 1) :
    let f := (∑ a, p a * ∑ i, (z (a i) : ℝ)) * M
    let diff := bits (ideal p (charged xi M z) zeta) - bits (ideal p xi zeta)
    f ≤ diff ∧ diff ≤ f + Fintype.card N := by
  have ht : (∑ a, pieces p xi a).trace = 1 := by
    rw [Matrix.trace_sum]
    simp only [pieces_mass p hxi,← Complex.ofReal_sum,hp',Complex.ofReal_one]
  have hv := fee_bits (pieces p xi) (fun a i => (z (a i):ℝ)) M (pieces_pos hp hxi) ht
    (fun a i => hz _)
  have hm : (mixture p (charged xi M z)).PosSemidef :=
    sum_pos _ (pieces_pos hp (charged_states hxi M z hz)) _
  have eq := vn_reindex (layout N B M) (mixture p (charged xi M z)) hm
  rw [regroup] at eq
  dsimp only at hv ⊢
  rw [ideal,ideal,← eq,bits,bits,← sub_div,sub_sub_sub_cancel_right]
  simp only [pieces_mass p hxi, Complex.ofReal_re] at hv
  exact hv

end Words
#print axioms charged_states
#print axioms regroup
#print axioms shifted
end QGapFee
