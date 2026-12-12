import QGapFee

/-!
# Basis changes and adjoining zero eigenvalues

The rectangular isometry lemma works with subnormalized states.
-/
noncomputable section
open Matrix Finset QGapCompiler QGapProjection
open scoped ComplexOrder
namespace QGapFee

variable {Z T : Type*} [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

def entropyRoots (p : Polynomial ℂ) : ℝ :=
   - (p.roots.map fun z => z.re * Real.log z.re).sum

lemma vn_roots (A : Matrix Z Z ℂ) (ha : A.IsHermitian) :
    vn A = entropyRoots A.charpoly := by
  rw [vn_eq ha, entropy, entropyRoots, ha.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  rfl

lemma vn_reindex (f : Z ≃ T) (A : Matrix Z Z ℂ) (ha : A.PosSemidef) :
    vn (reindex f f A) = vn A := by
  rw [vn_roots (reindex f f A) (ha.submatrix f.symm).isHermitian, charpoly_reindex,
    vn_roots A ha.isHermitian]

lemma add_zeros (p : Polynomial ℂ) (hp : p ≠ 0) (n : ℕ) :
    entropyRoots (Polynomial.X^n * p) = entropyRoots p := by
  rw [entropyRoots, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp),
    Polynomial.roots_X_pow, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul]
  simp [entropyRoots, Multiset.sum_nsmul]

lemma vn_swap (A : Matrix Z T ℂ) (B : Matrix T Z ℂ)
    (ha : (A*B).IsHermitian) (hb : (B*A).IsHermitian) : vn (A*B) = vn (B*A) := by
  rw [vn_roots _ ha, vn_roots _ hb]
  calc
    _ = entropyRoots (Polynomial.X ^ Fintype.card T * (A*B).charpoly) :=
      (add_zeros _ (charpoly_monic _).ne_zero _).symm
    _ = _ := by rw [charpoly_mul_comm', add_zeros _ (charpoly_monic _).ne_zero]

theorem vn_iso (V : Matrix T Z ℂ) (hv : Vᴴ * V = 1) (A : Matrix Z Z ℂ)
    (ha : A.PosSemidef) : vn (V * A * Vᴴ) = vn A := by
  have he := vn_swap (V*A) Vᴴ (ha.mul_mul_conjTranspose_same V).isHermitian
    (by rw [← Matrix.mul_assoc, hv, Matrix.one_mul]; exact ha.isHermitian)
  rwa [← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul] at he

def padIso (f : Z → T) : Matrix T Z ℂ :=
  Matrix.of fun i j => if i = f j then 1 else 0

theorem vn_cut (f : Z → T) (hf : Function.Injective f)
    (A : Matrix T T ℂ) (ha : A.PosSemidef)
    (hout : ∀ i j, A i j ≠ 0 → i ∈ Set.range f ∧ j ∈ Set.range f) :
    vn (A.submatrix f f) = vn A := by
  have hunit : (padIso f)ᴴ * padIso f = 1 := by
    ext i j
    simp [padIso,Matrix.mul_apply,hf.eq_iff,Matrix.one_apply,eq_comm]
  have he : padIso f * (A.submatrix f f) * (padIso f)ᴴ = A := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.conjTranspose_apply,padIso,
      Matrix.of_apply,ite_mul,one_mul,zero_mul]
    by_cases hx : i ∈ Set.range f
    · obtain ⟨x,rfl⟩ := hx
      by_cases hy : j ∈ Set.range f
      · obtain ⟨y,rfl⟩ := hy
        simp [hf.eq_iff]
      have hn : ∀ y, j ≠ f y := fun y h => hy ⟨y,h.symm⟩
      have hz : A (f x) j = 0 := by_contra fun h => hy (hout _ _ h).2
      simp [hn,hz]
    have hn : ∀ x, i ≠ f x := fun x h => hx ⟨x,h.symm⟩
    have hz : A i j = 0 := by_contra fun h => hx (hout _ _ h).1
    simp [hn,hz]
  simpa only [he] using (vn_iso (padIso f) hunit _ (ha.submatrix f)).symm

#print axioms vn_reindex
#print axioms vn_iso
#print axioms vn_cut
end QGapFee
