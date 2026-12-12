import QuantumCapacity.Signal.Score

/-! Physical calls indexed by N, and I edges per call. Regrouping uses
a fixed bijection of coordinates. It cannot depend on the tested word,
a measured flag, or the unknown input law. -/
noncomputable section
namespace QuantumCapacity.Signal
open QIT QGap.Activity QGap.FlagBridge Finset
open QGap.Resampling (Flags)
set_option synthInstance.maxSize 2048

variable {N I L A D : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype L] [DecidableEq L] (e : N × I ≃ L)

def slice (x : Values L) (n : N) : Values I where
  X i := x.X (e (n,i))
  Y i := x.Y (e (n,i))
  u i := x.u (e (n,i))
  v i := x.v (e (n,i))

def qubits : Quantum L ≃ (N → Quantum I) where
  toFun x n := Sum.elim (fun i => x (.inl (e (n,i)))) (fun i => x (.inr (e (n,i))))
  invFun y := Sum.elim (fun i => y (e.symm i).1 (.inl (e.symm i).2))
    (fun i => y (e.symm i).1 (.inr (e.symm i).2))
  left_inv x := by funext i; cases i <;> simp
  right_inv y := by funext n i; cases i <;> simp

def maskEquiv : Finset L ≃ (N → Finset I) where
  toFun s n := univ.filter fun i => e (n,i) ∈ s
  invFun t := univ.filter fun l => (e.symm l).2 ∈ t (e.symm l).1
  left_inv s := by ext i; simp
  right_inv t := by funext n; ext i; simp

omit [Fintype N] [DecidableEq N] in
@[simp] lemma mem_mask (s : Finset L) (n : N) (i : I) :
    i ∈ maskEquiv e s n ↔ e (n,i) ∈ s := by simp [maskEquiv]

def flagOrder : Flags L ≃ (N → Flags I) where
  toFun f n j := f (j.1,e (n,j.2))
  invFun g p := g (e.symm p.2).1 (p.1,(e.symm p.2).2)
  left_inv f := by funext p; simp
  right_inv g := by funext n j; simp

def records : Record L ≃ (N → Record I) where
  toFun r n := (flagOrder e r.1 n,maskEquiv e r.2.1 n,maskEquiv e r.2.2 n)
  invFun t := ((flagOrder e).symm (fun n => (t n).1),
    (maskEquiv e).symm (fun n => (t n).2.1), (maskEquiv e).symm (fun n => (t n).2.2))
  left_inv r := by simp
  right_inv t := by funext n; simp

def bobOrder (g : A ≃ (N → D)) : Bob L A ≃ (N → Bob I D) where
  toFun b n := ((qubits e b.1.1 n,g b.1.2 n),records e b.2 n)
  invFun b := (((qubits e).symm (fun n => (b n).1.1),g.symm (fun n => (b n).1.2)),
    (records e).symm (fun n => (b n).2))
  left_inv r := by simp
  right_inv t := by funext n; simp

def eveOrder : Eve L ≃ (N → Eve I) where
  toFun b n := (qubits e b.1 n,records e b.2 n)
  invFun b := ((qubits e).symm (fun n => (b n).1), (records e).symm (fun n => (b n).2))
  left_inv r := by simp
  right_inv t := by funext n; simp

omit [DecidableEq L] [DecidableEq N] [DecidableEq I] in
theorem prod_order {α : Type*} [CommMonoid α] (f : L → α) :
    (∏ i, f i) = ∏ n, ∏ i, f (e (n,i)) := by
  rw [← e.prod_comp f, Fintype.prod_prod_type]

omit [DecidableEq N] [DecidableEq I] [DecidableEq L] in
theorem flag_product (x : Values L) (f : Flags L) :
    QGap.Resampling.pmass (probabilities x) f =
      ∏ n, QGap.Resampling.pmass (probabilities (slice e x n)) (flagOrder e f n) := by
  simp only [QGap.Resampling.pmass, Fintype.prod_prod_type]
  conv_lhs => arg 2; ext j; rw [prod_order e]
  rw [prod_comm]
  rfl

omit [DecidableEq N] in
theorem frequency_product (a : Parameters) (x : Values L) (r : Record L) :
    frequency a x r = ∏ n, frequency a (slice e x n) (records e r n) := by
  simp only [frequency, maskWeight, QGapMasks.wt, prod_mul_distrib]
  rw [flag_product e, prod_order e (fun i =>
    if i ∈ r.2.1 then rateOf r.1 i else 1 - rateOf r.1 i),
    prod_order e (fun i => if i ∈ r.2.2 then activation a r.1 i else 1 - activation a r.1 i)]
  simp only [records, Equiv.coe_fn_mk, mem_mask]
  rfl

omit [DecidableEq N] in
theorem density_product (a : Parameters) (x : Values L) (U J : Finset L) (r c : Quantum L) :
    density a x U J r c = ∏ n, density a (slice e x n)
      (maskEquiv e U n) (maskEquiv e J n) (qubits e r n) (qubits e c n) := by
  simp only [density, complexify, Matrix.map_apply, Matrix.of_apply, Complex.ofReal_mul,
    Complex.ofReal_prod, prod_mul_distrib, mem_mask]
  conv_lhs =>
    arg 1; rw [prod_order e]
  conv_lhs =>
    arg 2; rw [prod_order e]
  rfl

end QuantumCapacity.Signal
end
