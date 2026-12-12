import QGapOperational
import QGapCompilerRound
import QuantumCapacity.Computability.Table

/-!
Connect the exact complex matrix semantics with the finite row-major
input format. Rational pairs are encoded by two signed fractions and
the fourth root of unity. The last theorem is a representability
statement, without a computability assumption on how a matrix is given.
-/
noncomputable section
namespace QuantumCapacity
open QGapCompiler
open scoped ComplexOrder

theorem Supplies.iff_choi (x : ChoiCode) (v : ℝ) :
    Supplies x v ↔
    x.2.2.length = ((x.1+1)*(x.2.1+1))^2 ∧
    Channel x.matrix ∧ regularized x.matrix = v := by
  constructor
  · rintro ⟨N, ⟨hsize, hm⟩, hv⟩
    refine ⟨hsize, hm ▸ channel_of_qit N, ?_⟩
    rw [← hm, ← Operational.capacity_eq, hv]
  · rintro ⟨hsize, h, hv⟩
    exact ⟨h.toQIT, ⟨hsize, h.toQIT_choi⟩, h.regularized_eq_quantumCapacity.symm.trans hv⟩

namespace QGapTable
open ScalarCode

def fraction (x : ℚ) : Fraction :=
  (x.num.toNat, (-x.num).toNat, x.den - 1)

theorem fraction_value (x : ℚ) : (fraction x).value = (x:ℝ) := by
  have hn : (x.num.toNat : ℝ) - (-x.num).toNat = x.num := by
    exact_mod_cast Int.toNat_sub_toNat_neg x.num
  rw [Fraction.value, fraction, Rat.cast_def]
  dsimp only
  rw [hn, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel x.den_pos]

def realCode (r : Fraction) : ScalarCode :=
  node 3 (node 2 (node 0 r.1 0) (node 0 r.2.1 0)) (node 4 (node 0 (r.2.2 + 1) 0) 0)

theorem realCode_value (r : Fraction) : value (realCode r) = (r.value : ℂ) := by
  simp only [realCode, value_node, applyOp, Fraction.value, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one,
    Nat.cast_add, Nat.cast_one, div_eq_mul_inv]

def pairCode (p : Fraction × Fraction) : ScalarCode :=
  node 1 (realCode p.1) (node 3 (realCode p.2) (node 7 3 1))

theorem fourth_root : value (node 7 3 1) = Complex.I := by
  rw [value_node]
  change ZMod.stdAddChar ((1:ℕ) : ZMod 4) = _
  rw [Nat.cast_one, ← Int.cast_one (R := ZMod 4), ZMod.stdAddChar_coe]
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  congr 1
  push_cast
  ring

theorem pairCode_value (p : Fraction × Fraction) :
    value (pairCode p) = (p.1.value : ℂ) + p.2.value * Complex.I := by
  rw [pairCode, value_node, value_node 3, fourth_root, realCode_value, realCode_value]
  rfl

theorem realCode_primrec : Primrec realCode := by
  open Primrec in
  exact node_primrec 3
    (node_primrec 2 (node_primrec 0 fst (const 0)) (node_primrec 0 (fst.comp snd) (const 0)))
    (node_primrec 4 (node_primrec 0 (succ.comp (snd.comp snd)) (const 0)) (const 0))

theorem pairCode_primrec : Primrec pairCode := by
  open Primrec in
  exact node_primrec 1 (realCode_primrec.comp fst)
    (node_primrec 3 (realCode_primrec.comp snd) (const _))

theorem pair_representable {z : ℂ} (h : Rational.Pair z) :
    ∃ p : Fraction × Fraction, value (pairCode p) = z := by
  obtain ⟨⟨x,hx⟩, ⟨y,hy⟩⟩ := h
  refine ⟨(fraction x, fraction y), ?_⟩
  rw [pairCode_value]
  dsimp only
  rw [fraction_value, fraction_value, ← hx, ← hy, Complex.re_add_im]

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] {J : Choi A B}

theorem supplies_matrix (h : Channel J) (a : Listing A) (b : Listing B)
    (f : A → B → A → B → ScalarCode)
    (hf : ∀ i k j l, value (f i k j l) = J (i,k) (j,l)) :
    Supplies (Serialize.table a b f) (regularized J) := by
  rw [h.regularized_eq_quantumCapacity]
  apply Serialize.supplies
  intro i k j l
  exact (hf i k j l).trans
    (congrArg (fun M : Choi A B => M (i,k) (j,l)) h.toQIT_choi.symm)

/-- Reindexing the axes of the row-major table preserves every entry. -/
theorem table_matrix (a : Listing A) (b : Listing B)
    (f : A → B → A → B → ScalarCode)
    (hf : ∀ i k j l, value (f i k j l) = J (i,k) (j,l)) :
    let x := Serialize.table a b f
    ∃ e : x.In × x.Out ≃ A × B, x.matrix = J.submatrix e e := by
  intro x
  have ha : x.1 + 1 = a.items.length := Nat.sub_add_cancel (a.length.symm ▸ Fintype.card_pos)
  have hb : x.2.1 + 1 = b.items.length := Nat.sub_add_cancel (b.length.symm ▸ Fintype.card_pos)
  let u : A ≃ x.In := a.index.trans (finCongr (ha.trans a.length).symm)
  let v : B ≃ x.Out := b.index.trans (finCongr (hb.trans b.length).symm)
  refine ⟨u.symm.prodCongr v.symm, ?_⟩
  ext ⟨i,k⟩ ⟨j,l⟩
  obtain ⟨i,rfl⟩ := u.surjective i
  obtain ⟨j,rfl⟩ := u.surjective j
  obtain ⟨k,rfl⟩ := v.surjective k
  obtain ⟨l,rfl⟩ := v.surjective l
  have hu (y : A) : (u y).val = a.items.idxOf y := rfl
  have hv (y : B) : (v y).val = b.items.idxOf y := rfl
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply,
    ChoiCode.matrix, Matrix.of_apply, ChoiCode.index, ha, hb, hu, hv]
  exact (congrArg value (Serialize.table_get a b f i k j l)).trans (hf i k j l)

theorem rational_table (h : Channel J) (hp : J.PosDef) (hr : ∀ i j, Rational.Pair (J i j))
    (a : Listing A) (b : Listing B) :
    ∃ p : A → B → A → B → Fraction × Fraction,
      let x := Serialize.table a b (fun i k j l => pairCode (p i k j l))
      (∀ i k j l, value (pairCode (p i k j l)) = J (i,k) (j,l)) ∧
      Supplies x (regularized J) ∧ x.matrix.PosDef ∧
      ∀ i j, Rational.Pair (x.matrix i j) := by
  choose p hpair using fun i k j l => pair_representable (hr (i,k) (j,l))
  let f := fun i k j l => pairCode (p i k j l)
  obtain ⟨e, he⟩ := table_matrix a b f hpair
  refine ⟨p, hpair, supplies_matrix h a b f hpair, ?_, ?_⟩
  · rw [he]
    exact hp.submatrix e.injective
  rw [he]
  exact fun i j => hr (e i) (e j)

#print axioms pairCode_primrec
#print axioms rational_table

end QGapTable
end QuantumCapacity
end
