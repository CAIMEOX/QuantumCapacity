import QGapOperationalEffective

/-! Direct entrywise checks on the rational code format and the selected
axis order. In particular the rounding routine does not permute axes. -/
noncomputable section
namespace QuantumCapacity.Grid
open QGapCompiler Effective ScalarCode

private theorem pos_fin {n : ℕ} (i : Fin n) : (order (Fin n)).items.idxOf i = i.val := by
  have h := position i
  rw [names_fin, Listing.index_val] at h
  rw [← h]
  have hlt : i.val < (List.range n).length := by simp
  change (List.range n).idxOf i.val = i.val
  simpa using List.nodup_range.idxOf_getElem i.val hlt

/-- The numerical entry encoded by two signed fractions. -/
def complexValue (p : Fraction × Fraction) : ℂ :=
  (p.1.value : ℂ) + p.2.value * Complex.I

theorem embed_entry (x : RationalCode) (i j : (embed x).In × (embed x).Out) :
    (embed x).matrix i j =
    complexValue (x.2.2.getD ((embed x).index i j) ((0,0,0),(0,0,0))) := by
  rw [ChoiCode.matrix, Matrix.of_apply]
  let k := (embed x).index i j
  change value ((x.2.2.map QGapTable.pairCode).getD k 0) = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases he : x.2.2[k]? with
  | none => simp [complexValue,Fraction.value]
  | some p => exact QGapTable.pairCode_value p

theorem embed_pair (x : RationalCode) (i j : (embed x).In × (embed x).Out) :
    Rational.Pair ((embed x).matrix i j) := by
  rw [embed_entry,complexValue]
  have hr (r : Fraction) : ∃ q : ℚ, r.value = (q:ℝ) :=
    ⟨((r.1:ℚ) - r.2.1) / (r.2.2 + 1), by simp [Fraction.value]⟩
  simp only [Rational.Pair,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,sub_zero,add_zero,
    Complex.add_im,Complex.mul_im,mul_one,zero_add]
  exact ⟨hr _,hr _⟩

/-- Equality with the specific unnormalized Choi entries, in their
original order including the distinguished output index zero. -/
theorem round_matrix {x : ChoiCode} (h : Channel x.matrix) :
    (embed (round x)).matrix = Rational.approx x.matrix (0 : x.Out) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  change x.In at i j
  change x.Out at k l
  let f := fun i k j l => QGapTable.pairCode (roundedEntry x i k j l)
  have ht := Serialize.table_get (order x.In) (order x.Out) f i k j l
  rw [pos_fin i,pos_fin k,pos_fin j,pos_fin l,Listing.length,Listing.length] at ht
  simp only [ChoiCode.In,ChoiCode.Out,Fintype.card_fin] at ht
  have htable : embed (round x) = Serialize.table (order x.In) (order x.Out) f :=
    embed_round x
  rw [← htable] at ht
  exact (congrArg value ht).trans (roundedEntry_eq h i k j l)

#print axioms embed_pair
#print axioms round_matrix

end QuantumCapacity.Grid
end
