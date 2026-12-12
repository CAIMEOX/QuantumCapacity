import QGapCompilerPrep

/-! The single-use isometry. Registers for the random table and the
measurement result have identical computational-basis copies on the
two sides, so it suffices to sum over a single pair of labels. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

attribute [local instance] outcomeDecidableEq
set_option synthInstance.maxSize 512

section Site
variable {X A B E : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [Fintype E] [DecidableEq X]

def site (c : X → A) (U : X → Matrix B B ℂ) (V : X → Matrix E E ℂ)
    (a : X) : Matrix (E × A) ((B × A) × (E × B)) ℂ :=
  Matrix.of fun i t => V a i.1 t.2.1 * U a t.1.1 t.2.2 * bell c a i.2 t.1.2

theorem site_orth (c : X → A) (hc : Function.Injective c) {U : X → Matrix B B ℂ}
    {V : X → Matrix E E ℂ} (hu : Normalized U) (hv : Normalized V) (a b : X) :
    (site c U V a * (site c U V b)ᴴ).trace = if a = b then 1 else 0 := by
  have h : (site c U V a * (site c U V b)ᴴ).trace =
      (V a * (V b)ᴴ).trace * (bell c a * (bell c b)ᴴ).trace * (U a * (U b)ᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, site, Matrix.of_apply, star_mul]
    simp only [sum_mul]
    simp only [mul_sum]
    simp only [sum_mul]
    refine sum_congr rfl fun _ _ => ?_
    conv_lhs => enter [2,x,2,y]; rw [sum_comm]
    conv_lhs => enter [2,x,2,y,2,z]; rw [sum_comm]
    conv_lhs => enter [2,x]; rw [sum_comm]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h, bell_orth c hc]
  by_cases he : a = b
  · subst b
    rw [hv, hu, ite_eq_left rfl, mul_one, mul_one]
  · rw [ite_eq_right he, mul_zero, zero_mul]

omit [DecidableEq X] [Fintype B] [Fintype E] in
lemma signals_product {N : Type*} [Fintype N]
    (c : X → A) (U : X → Matrix B B ℂ) (V : X → Matrix E E ℂ)
    (a : N → X) (e : (N → E) × (N → A)) (b : (N → B) × (N → A)) (h : N → E × B) :
    signals N c U V a e (b,h) =
      ∏ i, site c U V (a i) (e.1 i,e.2 i) ((b.1 i,b.2 i),h i) := by
  simp only [signals, oriented, product, site, Matrix.of_apply, prod_mul_distrib]
  rfl

end Site

section Isometry
variable {X B E H K O Y : Type*} [Fintype X] [DecidableEq X] [Fintype B] [Fintype E]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    [Fintype O] [DecidableEq O] [Fintype Y] {d : ℕ} [NeZero d]

abbrev Table (X : Type*) (d : ℕ) := (X → Key d) × (X → ZMod 4)
abbrev Letter (X K : Type*) (d : ℕ) := X × ZMod d × K

def tableAmp (r : Table X d) : ℂ := Real.sqrt (uniform r)

lemma tableAmp_sq (r : Table X d) : conj (tableAmp r) * tableAmp r = (uniform r : ℂ) := by
  rw [tableAmp, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (uniform_nonneg r)]

def channelU (r : Table X d) (a : X) (z i : ZMod d) :=
  ZMod.stdAddChar (r.2 a) * weyl (r.1 a) z i

omit [Fintype X] [DecidableEq X] in
lemma channelU_inner (r : Table X d) (a : X) (i j : ZMod d) :
    ∑ z, conj (channelU r a z i) * channelU r a z j = if i = j then 1 else 0 := by
  have h := congrArg (fun M : Matrix (ZMod d) (ZMod d) ℂ => M i j) (weyl_unit (r.1 a))
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine sum_congr rfl fun z _ => ?_
  have he : ZMod.stdAddChar (r.2 a) * conj (ZMod.stdAddChar (r.2 a)) = 1 := by
    rw [character_mul, sub_self, AddChar.map_zero_eq_one]
  rw [channelU, channelU, map_mul, Matrix.conjTranspose_apply, Complex.star_def, mul_mul_mul_comm, mul_comm
    (conj (ZMod.stdAddChar (r.2 a))), he, one_mul]

def filtered (w : O → ℝ) (W : O → Y → H × K → ℂ) (L : ℝ)
    (o : O) (y : Y) (k : K) (u : H → ℂ) :=
  ∑ h, QGapDesign.dilation w W L o y o (h,k) * u h

variable {w : O → ℝ} {W : O → Y → H × K → ℂ} {L : ℝ}

omit [Fintype K] in
lemma filter_inner (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : QGapProjection.First w W L)
    (k l : K) (u v : H → ℂ) :
    ∑ o, ∑ y, conj (filtered w W L o y k u) * filtered w W L o y l v =
      if k = l then ∑ h, conj (u h) * v h else 0 := by
  have hh (a b : H) : ∑ o, ∑ y, conj (QGapDesign.dilation w W L o y o (a,k)) *
      QGapDesign.dilation w W L o y o (b,l) = if a = b ∧ k = l then 1 else 0 := by
    have e := QGapDesign.isometry hw hL hf (a,k) (b,l)
    simpa only [QGapDesign.dilation, ite_true, Prod.mk.injEq, apply_ite (starRingEnd ℂ),
      map_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ] using e
  have step (o : O) (y : Y) :
      conj (filtered w W L o y k u) * filtered w W L o y l v =
        ∑ a, ∑ b, conj (QGapDesign.dilation w W L o y o (a,k)) *
          QGapDesign.dilation w W L o y o (b,l) * (conj (u a) * v b) := by
    rw [filtered, filtered, map_sum, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [map_mul]; ring
  simp_rw [step]
  conv_lhs => enter [2,o]; rw [sum_comm]; enter [2,a]; rw [sum_comm]
  conv_lhs => rw [sum_comm]; enter [2,a]; rw [sum_comm]
  simp only [← sum_mul, hh, ite_mul, one_mul, zero_mul]
  by_cases h : k = l <;> simp [h]

/-- A single-use branch amplitude conditional on the table.
The amplitude includes the measurement probability. -/
def branch (w : O → ℝ) (W : O → Y → H × K → ℂ) (L : ℝ)
    (psi : X → Matrix E (B × H) ℂ) (r : Table X d) (o : O)
    (e : E) (b : B) (z : ZMod d) (y : Y) (x : Letter X K d) :=
  filtered w W L o y x.2.2 (fun h => psi x.1 e (b,h)) * channelU r x.1 z x.2.1

def cell (w : O → ℝ) (W : O → Y → H × K → ℂ) (L : ℝ)
    (psi : X → Matrix E (B × H) ℂ) (r : Table X d) (o : O)
    (e : E) (b : B) (z : ZMod d) (y : Y) (x : Letter X K d) :=
  tableAmp r * branch w W L psi r o e b z y x

omit [Fintype X] [Fintype K] in
lemma branch_inner (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : QGapProjection.First w W L)
    (psi : X → Matrix E (B × H) ℂ)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (r : Table X d) (x x' : Letter X K d) :
    ∑ z, ∑ e, ∑ b, ∑ o, ∑ y, conj (branch w W L psi r o e b z y x) *
      branch w W L psi r o e b z y x' = if x = x' then 1 else 0 := by
  rcases x with ⟨a,i,k⟩
  rcases x' with ⟨a',i',k'⟩
  have hh (z : ZMod d) (e : E) (b : B) :
      ∑ o, ∑ y, conj (branch w W L psi r o e b z y (a,i,k)) *
        branch w W L psi r o e b z y (a',i',k') =
      (if k = k' then ∑ h, conj (psi a e (b,h)) * psi a' e (b,h) else 0) *
        (conj (channelU r a z i) * channelU r a' z i') := by
    rw [← filter_inner hw hL hf k k' (fun h => psi a e (b,h)) (fun h => psi a' e (b,h))]
    simp only [branch, map_mul, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h : ∑ e, ∑ b, ∑ h, conj (psi a e (b,h)) * psi a' e (b,h) =
      if a' = a then 1 else 0 := by
    rw [← hpsi]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply, Complex.star_def, mul_comm]
  simp only [hh, Prod.mk.injEq]
  by_cases hk : k = k'
  · simp only [hk, ite_true, and_true, ← sum_mul, h]
    by_cases ha : a = a'
    · subst a'
      simp only [ite_true, true_and, one_mul, channelU_inner]
    · simp [ha, Ne.symm ha]
  · simp [hk]

omit [Fintype K] in
theorem cell_isometry (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : QGapProjection.First w W L)
    (psi : X → Matrix E (B × H) ℂ)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (x x' : Letter X K d) :
    ∑ r, ∑ z, ∑ e, ∑ b, ∑ o, ∑ y, conj (cell w W L psi r o e b z y x) *
      cell w W L psi r o e b z y x' = if x = x' then 1 else 0 := by
  have h (r : Table X d) (z : ZMod d) (e : E) (b : B) (o : O) (y : Y) :
      conj (cell w W L psi r o e b z y x) * cell w W L psi r o e b z y x' =
      (uniform r : ℂ) * (conj (branch w W L psi r o e b z y x) *
                          branch w W L psi r o e b z y x') := by
    rw [cell, cell, map_mul, mul_mul_mul_comm, tableAmp_sq]
  simp only [h, ← mul_sum, branch_inner hw hL hf psi hpsi, ← sum_mul,
    ← Complex.ofReal_sum, uniform_total, Complex.ofReal_one, one_mul]

#print axioms site_orth
#print axioms cell_isometry
end Isometry
end QGapCompiler
