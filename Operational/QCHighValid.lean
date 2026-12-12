import QCHighSign
import QGapOperational
import QuantumCapacity.Description
import QuantumCapacity.Computability.Written
import Mathlib.LinearAlgebra.Matrix.Block

/-! Uniform admissibility tests for the input Choi descriptions.

The square factor is computed even on malformed matrices. A Gram identity
tests positive semidefiniteness, including singular matrices with a zero
pivot. For a positive semidefinite matrix the factor is triangular in the
enumeration order. Testing its diagonal then decides positive definiteness.
All comparisons are exact. No channel or matrix certificate is supplied to
the program. -/

namespace QuantumCapacity.ChoiCode

open Effective ScalarCode QGapCompiler
open scoped Matrix ComplexOrder
noncomputable section

section Algebra

variable {B : Type} [DecidableEq B]

private theorem factor_row_zero (l : List B) (M : Matrix B B ℂ) (i : B)
    (hz : ∀ j, M i j = 0) : ∀ j, factor l M i j = 0 := by
  induction l generalizing M with
  | nil => intro j; rfl
  | cons k l ih =>
    intro j
    rw [factor, Matrix.of_apply]
    split
    · simp [pivot, hz]
    · exact ih _ (fun a => by simp [QGapCompiler.residual, hz]) j

variable [Fintype B]

private theorem factor_lower (l : List B) (M : Matrix B B ℂ) (hm : M.PosSemidef)
    (i j : B) (h : l.idxOf i < l.idxOf j) : factor l M i j = 0 := by
  induction l generalizing M with
  | nil => rfl
  | cons k l ih =>
    rw [factor, Matrix.of_apply]
    by_cases hj : j = k
    · simp [hj] at h
    rw [ite_eq_right hj]
    by_cases hi : i = k
    · subst i
      apply factor_row_zero
      intro a
      rw [← (residual_pos hm k).isHermitian.apply, residual_zero hm, star_zero]
    · have h' : l.idxOf i < l.idxOf j := by
        simpa [List.idxOf_cons, Ne.symm hi, Ne.symm hj] using h
      exact ih _ (residual_pos hm k) h'

private theorem factor_det (l : List B) (hl : ∀ i, i ∈ l)
    (M : Matrix B B ℂ) (hm : M.PosSemidef) :
    (factor l M).det = ∏ i, factor l M i i := by
  let _ : LinearOrder B := LinearOrder.lift' (fun i => l.idxOf i)
    (fun i _ => (List.idxOf_inj (hl i)).mp)
  exact Matrix.det_of_isLowerTriangular _ (fun i j h => factor_lower l M hm i j h)

private theorem gram_test [Catalogue B] (M : Matrix B B ℂ) :
    M.PosSemidef ↔ factor (items B) M * (factor (items B) M)ᴴ = M := by
  constructor
  · intro hm
    exact factor_gram _ (order B).nodup _ hm (fun _ j hj => (hj (mem_items j)).elim)
  · intro he
    exact he ▸ Matrix.posSemidef_self_mul_conjTranspose _

private theorem strict_test [Catalogue B] (M : Matrix B B ℂ) :
    M.PosDef ↔ M.PosSemidef ∧ ∀ i, factor (items B) M i i ≠ 0 := by
  suffices ht : M.PosSemidef → (M.PosDef ↔ ∀ i, factor (items B) M i i ≠ 0) from
    ⟨fun h => ⟨h.posSemidef, (ht h.posSemidef).mp h⟩, fun h => (ht h.1).mpr h.2⟩
  intro hp
  have hd := congrArg Matrix.det ((gram_test M).mp hp)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, factor_det _ mem_items M hp] at hd
  rw [hp.posDef_iff_det_ne_zero, ← hd, mul_ne_zero_iff, star_ne_zero,
    and_self, Finset.prod_ne_zero_iff]
  simp

end Algebra


private abbrev Grid (B : Type) := B × B → ℕ
private abbrev State (B : Type) := Grid B × Grid B

private def advance {B : Type} [DecidableEq B] (u : State B) (k : B) : State B :=
  let m := u.1
  let inv := node 4 (m (k,k)) 0
  let invRoot := node 4 (node 6 (m (k,k)) 0) 0
  (fun p => node 2 (m p) (node 3 (m (p.1,k)) (node 3 inv (m (k,p.2)))),
   fun p => if p.2 = k then node 3 (m (p.1,k)) invRoot else u.2 p)

private def readGrid {B : Type} (M : Grid B) : Matrix B B ℂ :=
  Matrix.of fun i j => value (M (i,j))

private theorem residual_step {B : Type} [DecidableEq B] (u : State B) (k : B) :
    readGrid (advance u k).1 = QGapCompiler.residual (readGrid u.1) k := by
  ext i j
  simp only [readGrid, advance, QGapCompiler.residual, Matrix.of_apply, value_node, applyOp, mul_assoc]

private theorem factor_fold {B : Type} [DecidableEq B] (l : List B) (hl : l.Nodup)
    (u : State B) (i j : B) :
    readGrid (l.foldl advance u).2 i j =
      if j ∈ l then factor l (readGrid u.1) i j else readGrid u.2 i j := by
  induction l generalizing u with
  | nil => simp
  | cons k l ih =>
    obtain ⟨hk,hl⟩ := List.nodup_cons.mp hl
    rw [List.foldl_cons, ih hl, residual_step, factor, Matrix.of_apply]
    by_cases hj : j = k
    · subst j
      simp [advance, readGrid, hk, value_node, applyOp, pivot]
    · by_cases h : j ∈ l
      · simp [hj,h]
      · simp [advance, readGrid, h, hj]

private def factorGrid {B : Type} [DecidableEq B] [Catalogue B] (M : Grid B) : Grid B :=
  ((items B).foldl advance (M,fun _ => 0)).2

private theorem factor_read {B : Type} [DecidableEq B] [Catalogue B] (M : Grid B) :
    readGrid (factorGrid M) = factor (items B) (readGrid M) := by
  ext i j
  rw [factorGrid, factor_fold (items B) (order B).nodup, ite_eq_left (mem_items j)]

section EffectiveGrid

variable {ι A : Type} [Primcodable A] {s : ι → A} {U V : ι → Type}
  [∀ i, Numbering (U i)] [∀ i, Catalogue (U i)] [∀ i, Numbering (V i)]

/-- A finite list fold with a state type depending on the input.
The total primitive recursive step on names is only required to simulate
the mathematical update on names of genuine states and genuine items. -/
private theorem fold_states (e : Enum s U) {z : ∀ i, V i} (hz : Known s z)
    {f : ∀ i, V i → U i → V i}
    (hf : Known (extend s (fun i => V i × U i)) (fun p => f p.1 p.2.1 p.2.2)) :
    Known s (fun i => (items (U i)).foldl (f i) (z i)) := by
  obtain ⟨L,hL,eL⟩ := e.keys
  obtain ⟨Z,hZ,eZ⟩ := hz.code
  obtain ⟨F,hF,eF⟩ := hf.code
  let g := fun (a : A) (q : ℕ × ℕ) => F (a,Nat.pair q.1 q.2)
  have hg : Primrec₂ g := by
    open Primrec in
      exact Primrec₂.mk (hF.comp (fst.pair (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd))))
  refine ⟨_, Primrec.list_foldl hL hZ hg, fun i => ?_⟩
  rw [eL, eZ]
  suffices h : ∀ (l : List (U i)) (v : V i),
      (l.map name).foldl (fun b a => g (s i) (b,a)) (name v) = name (l.foldl (f i) v)
    from h _ _
  intro l
  induction l with
  | nil => intro v; rfl
  | cons a l ih =>
    intro v
    have he : g (s i) (name v,name a) = name (f i v a) := eF ⟨i,v,a⟩
    rw [List.map_cons, List.foldl_cons, he, List.foldl_cons, ih]

private theorem grid_entry (e : Enum s U) {M : ∀ i, Grid (U i)}
    (h : Known s M) {r c : ∀ i, U i} (hr : Known s r) (hc : Known s c) :
    Track s (fun i => M i (r i, c i)) :=
  (h.app (e.prod e) (hr.pair hc)).code

private theorem make_grid (e : Enum s U) {M : ∀ i, Grid (U i)}
    (h : Track (extend s (fun i => U i × U i)) (fun z => M z.1 z.2)) :
    Known s M :=
  (e.prod e).pi (V := fun _ => ℕ) h

private theorem binary {x y : ι → ℕ} (op : ℕ) (hx : Track s x) (hy : Track s y) :
    Track s (fun i => node op (x i) (y i)) :=
  hx.app hy (Primrec₂.mk (node_primrec op Primrec.fst Primrec.snd))

variable [∀ i, DecidableEq (U i)]

private theorem advance_known (e : Enum s U) {u : ∀ i, State (U i)} (h : Known s u)
    {k : ∀ i, U i} (hk : Known s k) : Known s (fun i => advance (u i) (k i)) := by
  let W := fun i => U i × U i
  have hi := (inner s W).fst
  have hj := (inner s W).snd
  have hm := h.fst.up W
  have hn := h.snd.up W
  have he := e.up W
  have hp := hk.up W
  have hd := grid_entry he hm hp hp
  have hcol := grid_entry he hm hi hp
  have hrow := grid_entry he hm hp hj
  apply Known.pair
  · apply make_grid e
    exact binary 2 (grid_entry he hm hi hj) (binary 3 hcol
      (binary 3 (binary 4 hd (Track.const 0)) hrow))
  · apply make_grid e
    exact (hj.eq hp).ite
      (binary 3 hcol (binary 4 (binary 6 hd (Track.const 0)) (Track.const 0)))
      (grid_entry he hn hi hj)

private theorem factor_known (e : Enum s U) {M : ∀ i, Grid (U i)} (h : Known s M) :
    Known s (fun i => factorGrid (M i)) := by
  let V := fun i => State (U i)
  let W := fun i => V i × U i
  have h₀ : Known s (fun i => (fun _ : U i × U i => (0 : ℕ))) := make_grid e (Track.const 0)
  have ha := inner s W
  have hf := advance_known (e.up W) ha.fst ha.snd
  exact (fold_states (V := V) (f := fun _ => advance) e (h.pair h₀) hf).snd

end EffectiveGrid


section Deciders

private theorem scalar_eq : PrimrecRel (fun a b : ℕ => value a = value b) := by
  have hr : PrimrecRel (fun a b : ℕ => (value a).re ≤ (value b).re) := by
    apply (real_sign.comp (node_primrec 2 Primrec.snd Primrec.fst)).of_eq
    intro p
    rw [value_node, applyOp, Complex.sub_re, sub_nonneg]
  have hi : PrimrecRel (fun a b : ℕ => (value a).im ≤ (value b).im) := by
    apply (imag_sign.comp (node_primrec 2 Primrec.snd Primrec.fst)).of_eq
    intro p
    rw [value_node, applyOp, Complex.sub_im, sub_nonneg]
  apply ((hr.and (hr.comp Primrec.snd Primrec.fst)).and
    (hi.and (hi.comp Primrec.snd Primrec.fst))).of_eq
  intro p
  exact ⟨fun h => Complex.ext (le_antisymm h.1.1 h.1.2) (le_antisymm h.2.1 h.2.2),
    fun h => by dsimp only at h ⊢; simp [h]⟩

variable {ι A : Type} [Primcodable A] {s : ι → A} {U : ι → Type}
    [∀ i, Numbering (U i)] [∀ i, Catalogue (U i)] [∀ i, Fintype (U i)]

private theorem equal_written {x y : ι → ℂ} (h : Written value s x) (k : Written value s y) :
    Decides s (fun i => x i = y i) := by
  classical
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  exact ((ha.pair hb).predicate (h := fun p : ℕ × ℕ => value p.1 = value p.2) scalar_eq).congr
    (fun i => by rw [ea,eb])

private theorem sum_written (e : Enum s U) {f : ∀ i, U i → ℂ}
    (h : Written value (extend s U) (fun z => f z.1 z.2)) :
    Written value s (fun i => ∑ x, f i x) :=
  Written.addUp e h value_zero
    (g := node 1) (Primrec₂.mk (node_primrec 1 Primrec.fst Primrec.snd))
    (fun a b => by rw [value_node, applyOp])

omit [∀ i, Fintype (U i)] in
private theorem read_written (e : Enum s U) {M : ∀ i, Grid (U i)} (h : Known s M)
    {r c : ∀ i, U i} (hr : Known s r) (hc : Known s c) :
    Written value s (fun i => readGrid (M i) (r i) (c i)) :=
  ⟨_, grid_entry e h hr hc, fun _ => rfl⟩

private theorem gram_written (e : Enum s U) {M : ∀ i, Grid (U i)} (h : Known s M)
    {r c : ∀ i, U i} (hr : Known s r) (hc : Known s c) :
    Written value s (fun i => (readGrid (M i) * (readGrid (M i))ᴴ) (r i) (c i)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply sum_written e
  have he := e.up U
  have hm := h.up U
  have hk := inner s U
  have hu := grid_entry he hm (hr.up U) hk
  have hv := grid_entry he hm (hc.up U) hk
  refine ⟨_, binary 3 hu (binary 5 hv (Track.const 0)), fun _ => ?_⟩
  rw [value_node, applyOp, value_node, applyOp]
  rfl

variable [∀ i, DecidableEq (U i)]

private theorem psd_decides (e : Enum s U) {M : ∀ i, Grid (U i)} (h : Known s M) :
    Decides s (fun i => (readGrid (M i)).PosSemidef) := by
  let W := fun i => U i × U i
  have hr := (inner s W).fst
  have hc := (inner s W).snd
  have hg := gram_written (e.up W) ((factor_known e h).up W) hr hc
  have hm := read_written (e.up W) (h.up W) hr hc
  apply Decides.congr (P := fun i => ∀ p : U i × U i,
      (readGrid (factorGrid (M i)) * (readGrid (factorGrid (M i)))ᴴ) p.1 p.2 =
        readGrid (M i) p.1 p.2)
  · exact (e.prod e).forall_ (equal_written hg hm)
  · intro i
    rw [gram_test, factor_read]
    exact ⟨fun h => Matrix.ext (fun a b => h (a,b)), fun h p => congrArg (fun m => m p.1 p.2) h⟩

private theorem pd_decides (e : Enum s U) {M : ∀ i, Grid (U i)} (h : Known s M) :
    Decides s (fun i => (readGrid (M i)).PosDef) := by
  have hc := inner s U
  have hd := read_written (e.up U) ((factor_known e h).up U) hc hc
  have hz : Written value (extend s U) (fun _ => 0) := (Written.const 0).congr (fun _ => value_zero)
  have hp : Decides s (fun i => ∀ j, readGrid (factorGrid (M i)) j j ≠ 0) :=
    e.forall_ (equal_written hd hz).not
  exact ((psd_decides e h).and hp).congr (fun i => by rw [strict_test, factor_read])

end Deciders


private def inputGrid (x : ChoiCode) : Grid (x.In × x.Out) :=
  fun p => x.2.2.getD (x.index p.1 p.2) 0

private theorem input_enum : Enum id In := Enum.fin (Track.input (id : ChoiCode → ChoiCode)).fst.succ

private theorem output_enum : Enum id Out :=
  Enum.fin (Track.input (id : ChoiCode → ChoiCode)).snd.fst.succ

private theorem input_known : Known id inputGrid := by
  apply make_grid (input_enum.prod output_enum)
  let W := fun x : ChoiCode => (x.In × x.Out) × (x.In × x.Out)
  have hx := outer id W
  have hp := inner id W
  have hi := hp.fst
  have hj := hp.snd
  have d := hx.snd.fst.succ
  have a := hx.fst.succ
  have u := (hi.fst.fin.mul d).add hi.snd.fin
  have v := ((u.mul a).add hj.fst.fin).mul d
  exact hx.snd.snd.read (v.add hj.snd.fin) 0

private theorem trace_decides :
    Decides id (fun x : ChoiCode => ∀ i j : x.In,
      (∑ b : x.Out, x.matrix (i,b) (j,b)) = if i = j then 1 else 0) := by
  let W := fun x : ChoiCode => x.In × x.In
  let Y := fun z : Σ x, W x => z.1.Out
  have hi := (inner id W).fst
  have hj := (inner id W).snd
  have hb := inner (extend id W) Y
  have hentry := read_written (((input_enum.prod output_enum).up W).up Y) ((input_known.up W).up Y)
    ((hi.up Y).pair hb) ((hj.up Y).pair hb)
  have hsum : Written value (extend id W)
      (fun z => ∑ b, z.1.matrix (z.2.1,b) (z.2.2,b)) :=
    sum_written (output_enum.up W) hentry
  have htarget : Written value (extend id W)
      (fun z => if z.2.1 = z.2.2 then 1 else 0) := by
    apply Written.ite (hi.eq hj)
    · exact (Written.const (node 0 1 0)).congr (fun _ => by rw [value_node, applyOp, Nat.cast_one])
    · exact (Written.const 0).congr (fun _ => value_zero)
  apply Decides.congr (P := fun x => ∀ p : W x,
    (∑ b, x.matrix (p.1,b) (p.2,b)) = if p.1 = p.2 then 1 else 0)
  · exact (input_enum.prod input_enum).forall_ (equal_written hsum htarget)
  · intro x
    exact ⟨fun h i j => h (i,j), fun h p => h p.1 p.2⟩

private theorem length_decides : Decides id (fun x : ChoiCode =>
    x.2.2.length = ((x.1 + 1) * (x.2.1 + 1)) ^ 2) := by
  have hx := Track.input (id : ChoiCode → ChoiCode)
  exact hx.snd.snd.length.eq ((hx.fst.succ.mul hx.snd.fst.succ).pow (Track.const 2))

private theorem prim_of_decides {A : Type} [Primcodable A] {P : A → Prop}
    (h : Decides id P) : PrimrecPred P := by
  classical
  obtain ⟨g,hg,he⟩ := h.bool
  exact Primrec.primrecPred (hg.of_eq he)

/-- Positive semidefiniteness of the decoded matrix is decidable on all codes. -/
theorem posSemidef_primrec : PrimrecPred (fun x : ChoiCode => x.matrix.PosSemidef) :=
  prim_of_decides (psd_decides (input_enum.prod output_enum) input_known)

/-- Positive definiteness does not require an eigenvalue oracle. -/
theorem posDef_primrec : PrimrecPred (fun x : ChoiCode => x.matrix.PosDef) :=
  prim_of_decides (pd_decides (input_enum.prod output_enum) input_known)

/-- Exact validity includes the length, complete positivity and trace
preservation. The program never receives a witness to any of them. -/
theorem valid_primrec : PrimrecPred (fun x : ChoiCode => ∃ N : x.System, x.Presents N) := by
  apply ((prim_of_decides length_decides).and
    (posSemidef_primrec.and (prim_of_decides trace_decides))).of_eq
  intro x
  constructor
  · rintro ⟨hl,hp,ht⟩
    have hc : Channel x.matrix := ⟨hp,ht⟩
    exact ⟨hc.toQIT,hl,hc.toQIT_choi⟩
  · rintro ⟨N,hl,he⟩
    have hc := channel_of_qit N
    rw [he] at hc
    exact ⟨hl,hc.positive,hc.tp⟩

theorem posDef_valid_primrec :
    PrimrecPred (fun x : ChoiCode => x.matrix.PosDef ∧ ∃ N : x.System, x.Presents N) :=
  posDef_primrec.and valid_primrec

#print axioms posSemidef_primrec
#print axioms posDef_primrec
#print axioms valid_primrec
#print axioms posDef_valid_primrec

end
end QuantumCapacity.ChoiCode

