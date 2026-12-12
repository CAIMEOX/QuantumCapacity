import QGapOperationalCut
import QuantumCapacity.Computability.Objects

/-!
Uniform postprocessing of any finite algebraic input table to a strictly
positive rational table. The exact denominator is common to all entries.
No test of matrix rank, minimum eigenvalue or optimal input is used.
-/
noncomputable section
namespace QuantumCapacity.Grid
open QGapCompiler Effective ScalarCode
open scoped ComplexOrder

def margin (x : ChoiCode) :=
  Rational.budget (Fintype.card (x.In × x.Out)) (Fintype.card x.Out)

def steps (x : ChoiCode) :=
  Rational.resolution (Fintype.card (x.In × x.Out)) (Fintype.card x.Out) (margin x)

theorem margin_pos (x : ChoiCode) : 0 < margin x := Rational.budget_pos x.In x.Out

theorem steps_pos (x : ChoiCode) : 0 < steps x := by
  have := margin_pos x
  unfold steps Rational.resolution
  positivity

def raw (x : ChoiCode) (i : x.In) (k : x.Out) (j : x.In) (l : x.Out) : Gaussian :=
  nearby (x.2.2.getD (x.index (i,k) (j,l)) 0) (steps x) (Fintype.card x.In)

def repaired (x : ChoiCode) (i : x.In) (k : x.Out) (j : x.In) (l : x.Out) : Gaussian :=
  plus (raw x i k j l) (if k = 0 ∧ l = 0 then
    plus (nat (if i = j then 2 * steps x else 0))
      (neg (sum ((items x.Out).map fun t => raw x i t j t))) else nat 0)

def roundedEntry (x : ChoiCode) (i : x.In) (k : x.Out) (j : x.In) (l : x.Out) :
    Fraction × Fraction :=
  divide (plus (scale (margin x) (repaired x i k j l))
    (nat (if i = j ∧ k = l then 2 * steps x else 0)))
    ((2 * steps x) * (margin x + Fintype.card x.Out))

abbrev RationalCode := ℕ × ℕ × List (Fraction × Fraction)

def embed (x : RationalCode) : ChoiCode := (x.1, x.2.1, x.2.2.map QGapTable.pairCode)

def round (x : ChoiCode) : RationalCode :=
  (x.1, x.2.1, (items x.In).flatMap fun i => (items x.Out).flatMap fun k =>
    (items x.In).flatMap fun j => (items x.Out).map (roundedEntry x i k j))

theorem embed_round (x : ChoiCode) :
    embed (round x) = Serialize.table (order x.In) (order x.Out)
      (fun i k j l => QGapTable.pairCode (roundedEntry x i k j l)) := by
  simp only [embed,round,Serialize.table,List.map_flatMap,List.map_map,items,
    Listing.length,ChoiCode.In,ChoiCode.Out,Fintype.card_fin,Nat.add_sub_cancel]
  rfl

variable {x : ChoiCode} (h : Channel x.matrix)
  (i : x.In) (k : x.Out) (j : x.In) (l : x.Out)
include h

theorem raw_eq : val (raw x i k j l) =
    ↑(2*steps x : ℕ) * Rational.nearby (steps x) (x.matrix (i,k) (j,l)) := by
  have hb := Rational.entry_bound h.positive (i,k) (j,l)
  rw [channel_trace h, Complex.natCast_re] at hb
  exact nearby_eq _ _ _ hb (steps_pos x)

theorem repaired_eq : val (repaired x i k j l) =
    ↑(2*steps x : ℕ) *
      Rational.base x.matrix (0 : x.Out) (margin x) (i,k) (j,l) := by
  rw [repaired, val_plus, raw_eq h, Rational.base, Rational.rounded, Rational.repair,
    Matrix.of_apply, Matrix.map_apply, mul_add]
  congr 1
  split
  · rw [val_plus, val_nat, val_neg, val_sum, List.map_map, items, ← List.sum_toFinset _
      (order x.Out).nodup]
    have hall : (order x.Out).items.toFinset = Finset.univ := by
      ext y
      simp [(order x.Out).full y]
    rw [hall,part, Matrix.of_apply, mul_sub, Finset.mul_sum]
    simp only [Function.comp_def,raw_eq h,Matrix.map_apply, Matrix.one_apply, steps,
      mul_ite, mul_one, mul_zero, Nat.cast_ite, Nat.cast_zero, sub_eq_add_neg]
  · rw [val_nat, Nat.cast_zero, mul_zero]

omit h in
private theorem normalize (d n r : ℕ) (hr : 0 < r) (hn : 0 < n) (z w : ℂ) :
    ((r:ℂ) * (n * z) + n * w) / ↑(n * (r+d) : ℕ) =
      (Rational.scale d r : ℂ) * (z + Complex.ofReal ((r:ℝ)⁻¹) * w) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrd : (r:ℂ) + d ≠ 0 := by exact_mod_cast (Nat.add_pos_left hr d).ne'
  unfold Rational.scale
  push_cast
  rw [show (1:ℂ) + (r:ℂ)⁻¹ * d = (r + (d:ℂ)) / r by field_simp, inv_div]
  field_simp

theorem roundedEntry_eq : value (QGapTable.pairCode (roundedEntry x i k j l)) =
    Rational.approx x.matrix (0 : x.Out) (i,k) (j,l) := by
  have hn := Nat.mul_pos (by decide : 0 < 2) (steps_pos x)
  have hr := margin_pos x
  rw [roundedEntry, val_divide _ _ (Nat.mul_pos hn (Nat.add_pos_left hr _)),
    val_plus, val_scale, repaired_eq h, val_nat]
  have hid : (↑(if i = j ∧ k = l then 2*steps x else 0) : ℂ) =
      ↑(2*steps x : ℕ) * (1 : Choi x.In x.Out) (i,k) (j,l) := by
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split <;> simp
  rw [hid, normalize _ _ _ hr hn, Rational.approx, Rational.regular, Matrix.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  rfl

omit h in
/-- A single procedure on the finite code, with precision and dimensions
independent of unknown coding witnesses. -/
theorem transfer {v : ℝ} (hx : Supplies x v) :
    let y := embed (round x)
    y.matrix.PosDef ∧ (∀ i j, Rational.Pair (y.matrix i j)) ∧
    ∃ w, Supplies y w ∧ |w-v| < 1 := by
  obtain ⟨_, hJ, hv⟩ := (Supplies.iff_choi x v).mp hx
  obtain ⟨hp,hr,hK,hd⟩ := Rational.transfer hJ 0
  let f := fun i k j l => QGapTable.pairCode (roundedEntry x i k j l)
  obtain ⟨e,he⟩ := QGapTable.table_matrix (order x.In) (order x.Out) f (roundedEntry_eq hJ)
  dsimp only
  rw [embed_round]
  refine ⟨?_,?_,_,QGapTable.supplies_matrix hK (order x.In) (order x.Out) f (roundedEntry_eq hJ),
    hv ▸ hd⟩
  · rw [he]
    exact hp.submatrix e.injective
  rw [he]
  exact fun i j => hr (e i) (e j)

#print axioms transfer

end QuantumCapacity.Grid
end
