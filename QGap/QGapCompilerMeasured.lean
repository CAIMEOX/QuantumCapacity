import QGapCompilerUpper

/-! Physical measurement blocks for both sides of one joint pure state.
For a given table the label law is computed from the subnormalized Gram
matrices. The comparison weights of the design never replace this law. -/
noncomputable section
open Matrix Finset QGapProjection
open scoped ComplexConjugate ComplexOrder Kronecker
namespace QGapCompiler

section Classical
variable {O Z T : Type*} [Fintype O] [Fintype Z] [DecidableEq Z] [Fintype T]

/-- Contribution to conditional entropy of a subnormalized block. -/
def piece (A : Matrix Z Z ℂ) := vn A + A.trace.re * Real.log A.trace.re

def actual (G : O → Matrix Z Z ℂ) := ∑ o, piece (G o)

omit [Fintype O] [DecidableEq Z] in
lemma trace_law (G : O → Matrix Z Z ℂ) (o : O) :
    (G o).trace.re = QGapDesign.law (fun o => G o) o := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, QGapDesign.law]

lemma actual_eq {G : O → Matrix Z Z ℂ} {s : O → Z → ℝ} {U : O → Z → Z → ℂ}
    (hb : Blocks (fun o => G o) s U) :
    actual G = QGapDesign.conditional (QGapDesign.law (fun o => G o)) s := by
  refine sum_congr rfl fun o _ => ?_
  have he : vn (G o) = entropy (s o) := block_vn hb o
  rw [piece, he, trace_law, QGapDesign.law_eq hb]
  exact (entropy_rescale _ (hb.nonneg o)).symm

omit [Fintype O] in
lemma gram_actual_eq {G : O → Matrix Z T ℂ} :
    ∃ (s : O → Z → ℝ) (U : O → Z → Z → ℂ),
      Blocks (fun o => G o * (G o)ᴴ) s U := by
  refine blocks_of_gram _ (fun o => G o) 1 zero_le_one ?_
  intro o i j
  rw [Complex.ofReal_one, one_mul]
  rfl

lemma actual_upper {G : O → Matrix Z T ℂ} {R : Type*} [Fintype R] [DecidableEq R]
    {π : Z → R} {p : R → ℝ}
    (hm : Marginal (fun _ => 1) (fun o => G o * (G o)ᴴ) π p)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {D : ℝ} (hd : 0 < D) (hd' : ∑ x, p (π x) = D) :
    actual (fun o => G o * (G o)ᴴ) ≤ entropy p + Real.log D := by
  obtain ⟨s,U,hb⟩ := gram_actual_eq (G := G)
  have he := conditional_upper hb hm (fun _ => zero_le_one) hp ht hd hd'
  rw [actual_eq (G := fun o => G o * (G o)ᴴ) hb]
  simpa only [condEntropy, one_mul, QGapDesign.conditional, QGapDesign.law_eq hb] using he

omit [DecidableEq Z] [Fintype Z] in
lemma gram_hermitian (A : Matrix Z T ℂ) : (A * Aᴴ).IsHermitian :=
  isHermitian_mul_conjTranspose_self _

lemma actual_unitary (A : O → Matrix Z T ℂ) (V : Matrix Z Z ℂ) (hv : Vᴴ * V = 1) :
    actual (fun o => V * A o * (V * A o)ᴴ) = actual (fun o => A o * (A o)ᴴ) := by
  refine sum_congr rfl fun o _ => ?_
  have hc : V * A o * (V * A o)ᴴ = V * (A o * (A o)ᴴ) * Vᴴ := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V (A o)]
  have hc' : (V * A o * (V * A o)ᴴ).charpoly = (A o * (A o)ᴴ).charpoly := by
    rw [hc, charpoly_mul_comm, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  have ht : (V * A o * (V * A o)ᴴ).trace = (A o * (A o)ᴴ).trace := by
    rw [hc, trace_mul_cycle, hv, Matrix.one_mul]
  have h := (gram_hermitian (V * A o)).eigenvalues_eq_eigenvalues_iff (gram_hermitian (A o))
  rw [piece, piece, ht, vn_eq (gram_hermitian _), vn_eq (gram_hermitian (A o)), h.mpr hc']

end Classical

section Coordinates
variable {R A T : Type*} [Fintype R] [DecidableEq R] [Fintype A] [Fintype T]

def flatten (u : R → A → T → ℂ) : Matrix R (A × T) ℂ :=
  Matrix.of fun i x => u i x.1 x.2

def before (u : R → A → T → ℂ) := flatten u * (flatten u)ᴴ

def basis (V : Matrix R R ℂ) (u : R → A → T → ℂ) (i : R) (x : A) (t : T) :=
  ∑ j, V i j * u j x t

omit [DecidableEq R] [Fintype A] [Fintype T] in
lemma flatten_basis (V : Matrix R R ℂ) (u : R → A → T → ℂ) :
    flatten (basis V u) = V * flatten u := by
  ext; rfl

omit [DecidableEq R] [Fintype R] in
lemma before_apply (u : R → A → T → ℂ) (i j : R) :
    before u i j = ∑ x, bracket (u i x) (u j x) := by
  simp only [before, flatten, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type, bracket, Complex.star_def]

omit [DecidableEq R] [Fintype A] in
lemma basis_entry (V : Matrix R R ℂ) (u : R → A → T → ℂ)
    (i j : R) (x y : A) :
    entry (basis V u) i j x y = ∑ k, ∑ l, V i k * entry u k l x y * conj (V j l) := by
  simp only [entry, basis, bracket, map_sum, map_mul, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Choose the spectral coordinates required by the second moment
lemmas. This change acts only on the unmeasured system R. -/
theorem diagonalize (u : R → A → T → ℂ) (ht : (before u).trace = 1) :
    ∃ (V : Matrix R R ℂ) (p : R → ℝ), Vᴴ * V = 1 ∧
      Spectrum (basis V u) p ∧ vn (before u) = entropy p := by
  let h : (before u).IsHermitian := gram_hermitian _
  let U : Matrix R R ℂ := h.eigenvectorUnitary
  refine ⟨Uᴴ,h.eigenvalues,?_,⟨?_,?_⟩,vn_eq h⟩
  · rw [conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self _
  · intro i j
    have e : before (basis Uᴴ u) = QGapCollision.ref h.eigenvalues := by
      rw [before, flatten_basis, conjTranspose_mul, conjTranspose_conjTranspose,
        ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ (flatten u)]
      exact QGapCollision.spectral_diag h
    rw [← before_apply, e, QGapCollision.ref, Matrix.diagonal_apply]
  · rw [total_eigs, ht, Complex.one_re]

end Coordinates

section Measure
open QGapDesign
variable {I O C Y R T : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
    [Fintype R] [DecidableEq R] [Fintype T]
    (w : O → ℝ) (W : O → Y → C → ℂ) (L : ℝ)

def retainedAmp (u : R → (I → C) → T → ℂ) (o : I → O) :
    Matrix (R × (I → Y)) T ℂ :=
  Matrix.of fun z t => ∑ x, copies w W L o z.2 o x * u z.1 x t

def tracedAmp (u : R → (I → C) → T → ℂ) (o : I → O) :
    Matrix R ((I → Y) × T) ℂ :=
  Matrix.of fun i t => retainedAmp w W L u o (i,t.1) t.2

def retain (u : R → (I → C) → T → ℂ) (o : I → O) :=
  retainedAmp w W L u o * (retainedAmp w W L u o)ᴴ

def forget (u : R → (I → C) → T → ℂ) (o : I → O) :=
  tracedAmp w W L u o * (tracedAmp w W L u o)ᴴ

omit [Fintype R] [DecidableEq R] [Fintype O] [Fintype Y] [DecidableEq Y] [DecidableEq C] in
lemma retain_apply (u : R → (I → C) → T → ℂ) (o : I → O) (i j : R) (a b : I → Y) :
    retain w W L u o (i,a) (j,b) =
      ∑ x, ∑ y, copies w W L o a o x * entry u i j x y * conj (copies w W L o b o y) := by
  simp only [retain, retainedAmp, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.star_def, entry, bracket, map_sum, map_mul, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq Y] [DecidableEq C] in
lemma forget_apply (u : R → (I → C) → T → ℂ) (o : I → O) (i j : R) :
    forget w W L u o i j = ∑ a, retain w W L u o (i,a) (j,a) := by
  simp only [retain, forget, tracedAmp, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fintype.sum_prod_type]

omit [Fintype R] [DecidableEq R] [DecidableEq Y] [DecidableEq C] in
lemma forget_eq (u : R → (I → C) → T → ℂ) (o : I → O) (i j : R) :
    forget w W L u o i j = environment w W L u o o i j := by
  rw [forget_apply, environment, sum_eq_single o]
  · simp only [retain_apply]
  · intro b _ h
    simp [copies_factor, h]
  · simp

omit [DecidableEq R] [Fintype O] [DecidableEq C] [Fintype T] in
lemma retained_basis (V : Matrix R R ℂ) (u : R → (I → C) → T → ℂ) (o : I → O) :
    retainedAmp w W L (basis V u) o =
      (V ⊗ₖ (1 : Matrix (I → Y) (I → Y) ℂ)) * retainedAmp w W L u o := by
  ext ⟨i,a⟩ t
  simp only [retainedAmp, basis, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq R] [Fintype O] [DecidableEq C] [Fintype T] [Fintype Y] [DecidableEq Y] in
lemma traced_basis (V : Matrix R R ℂ) (u : R → (I → C) → T → ℂ) (o : I → O) :
    tracedAmp w W L (basis V u) o = V * tracedAmp w W L u o := by
  ext i t
  simp only [tracedAmp, retainedAmp, basis, Matrix.mul_apply, Matrix.of_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq C] in
lemma retain_actual_basis (V : Matrix R R ℂ) (hv : Vᴴ * V = 1)
    (u : R → (I → C) → T → ℂ) :
    actual (retain w W L (basis V u)) = actual (retain w W L u) := by
  have hu : (V ⊗ₖ (1 : Matrix (I → Y) (I → Y) ℂ))ᴴ * (V ⊗ₖ 1) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hv,
      Matrix.one_mul, one_kronecker_one]
  unfold retain
  simp only [retained_basis]
  exact actual_unitary _ _ hu

omit [DecidableEq C] [DecidableEq Y] in
lemma forget_actual_basis (V : Matrix R R ℂ) (hv : Vᴴ * V = 1)
    (u : R → (I → C) → T → ℂ) :
    actual (forget w W L (basis V u)) = actual (forget w W L u) := by
  unfold forget
  simp only [traced_basis]
  exact actual_unitary _ _ hv

section Packing
variable {w W L}
omit [DecidableEq Y] in
lemma forgotten_marginal (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : First w W L)
    {u : R → (I → C) → T → ℂ} {p : R → ℝ} (hs : Spectrum u p) :
    Marginal (fun _ => 1) (fun o => forget w W L u o) id p := by
  intro f
  rw [← hf.marginalR hs f]
  simp only [one_mul, forget_eq, environment_block hw hL, ite_true,
    Complex.mul_re, Complex.ofReal_im, zero_mul, Complex.ofReal_re, sub_zero,
    mul_sum, mul_assoc]

omit [DecidableEq Y] in
lemma retained_marginal (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : First w W L)
    {u : R → (I → C) → T → ℂ} {p : R → ℝ} (hs : Spectrum u p) :
    Marginal (fun _ => 1) (fun o => retain w W L u o) Prod.fst p := by
  intro f
  rw [← forgotten_marginal hw hL hf hs f]
  simp only [id_eq, forget_apply, Complex.re_sum, Fintype.sum_prod_type, sum_mul]

omit [DecidableEq Y] in
lemma forget_upper (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : First w W L)
    (u : R → (I → C) → T → ℂ) (ht : (before u).trace = 1) :
    actual (forget w W L u) ≤ vn (before u) := by
  obtain ⟨V,p,hv,hs,he⟩ := diagonalize u ht
  have h := actual_upper (G := tracedAmp w W L (basis V u))
    (forgotten_marginal hw hL hf hs) hs.nonneg hs.total zero_lt_one hs.total
  rw [← forget_actual_basis w W L V hv, he]
  rw [Real.log_one, add_zero] at h
  exact h

lemma retain_upper [Nonempty Y] (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : First w W L)
    (u : R → (I → C) → T → ℂ) (ht : (before u).trace = 1) :
    actual (retain w W L u) ≤ vn (before u) + Fintype.card I * Real.log (Fintype.card Y) := by
  obtain ⟨V,p,hv,hs,he⟩ := diagonalize u ht
  have hd : ∑ x : R × (I → Y), p x.1 = (Fintype.card Y : ℝ) ^ Fintype.card I := by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, hs.total, mul_one, Fintype.card_fun, Nat.cast_pow]
  have h := actual_upper (G := retainedAmp w W L (basis V u))
    (retained_marginal hw hL hf hs) hs.nonneg hs.total (by positivity) hd
  rw [← retain_actual_basis w W L V hv, he]
  rw [Real.log_pow] at h
  exact h

end Packing
end Measure

section Explicit
open QGapDesign
variable {I C Y J R T : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype R] [DecidableEq R] [Fintype T]

local instance outcomeDecidableEq (A B : Type*) [Fintype A] [DecidableEq A] [DecidableEq B] :
    DecidableEq (Outcome A B) := inferInstance

def loss (e L D z : ℝ) := z * Real.log e + Real.log (1 + L ^ (1-z) * D ^ (-z))

/-- The loss bound in (38) on the actual environmental blocks, without
a spectral-basis hypothesis and allowing arbitrary quantum side inputs. -/
theorem q15_any (f : C ≃ Y × J) (hL : 2 ≤ Fintype.card J)
    (u : R → (I → C) → T → ℂ) (ht : (before u).trace = 1)
    {e z : ℝ} (he : 0 < e) (hr : (Fintype.card R : ℝ) ≤ e ^ Fintype.card I)
    (hz : 0 < z) (hz' : z < 1) :
    vn (before u) - actual (forget weight (QGapDesign.rows f) (Fintype.card J) u) ≤
      Fintype.card I * loss e (Fintype.card J) (Fintype.card Y) z := by
  obtain ⟨V,p,hv,hs,heq⟩ := diagonalize u ht
  obtain ⟨s,U,hb,_,_,h⟩ := physical_q15 f hL hs he hr hz hz'
  let A := forget weight (QGapDesign.rows f) (Fintype.card J) (basis V u)
  have eq : (fun o => A o) = fun o =>
      Matrix.of (QGapDesign.environment weight (QGapDesign.rows f) (Fintype.card J)
        (basis V u) o o) := by
    funext o
    ext i j
    exact forget_eq _ _ _ _ o i j
  rw [heq, ← forget_actual_basis _ _ _ V hv]
  change entropy p - actual (fun o => A o) ≤ _
  rw [eq]
  rw [← actual_eq hb] at h
  exact h

#print axioms q15_any
#print axioms retain_upper
#print axioms forget_upper
end Explicit
end QGapCompiler
