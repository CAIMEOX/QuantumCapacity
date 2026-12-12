import QuantumCapacity.Computability.Expressions

/-! Primitive recursion on varying finite matrices. A program maintains
a table of syntax trees, not a table of complex numbers. It executes
exactly the residual updates of the algebraic Gram factor, even if the
current diagonal entry is zero. -/
noncomputable section
namespace QuantumCapacity.Effective
open QGapCompiler ScalarCode
open scoped Classical

variable {ι A : Type} [Primcodable A] {s : ι → A}
  {U V : ι → Type} [∀ i, Numbering (U i)] [∀ i, Numbering (V i)]

/-- The state sort and the letter sort may depend on the raw input. -/
theorem Known.iterate {l : ∀ i, List (U i)} {v : ∀ i, V i}
    (hl : Known s l) (hv : Known s v) (f : ∀ i, V i → U i → V i)
    (hf : Known (extend (extend s V) (fun z => U z.1))
      (fun z => f z.1.1 z.1.2 z.2)) :
    Known s (fun i => (l i).foldl (f i) (v i)) := by
  obtain ⟨L,hL,eL⟩ := hl.list
  obtain ⟨Z,hZ,eZ⟩ := hv.code
  obtain ⟨F,hF,eF⟩ := hf.code
  have hg : Primrec₂ (fun a : A => fun b : ℕ × ℕ => F ((a,b.1),b.2)) :=
    (hF.comp ((Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd))).to₂
  refine ⟨_, Primrec.list_foldl hL hZ hg,fun i => ?_⟩
  rw [eL,eZ]
  dsimp only
  generalize v i = u
  induction l i generalizing u with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    have e : F ((s i,name u),name b) = name (f i u b) := eF ⟨⟨i,u⟩,b⟩
    rw [e]
    exact ih _

theorem Known.before [∀ i, Catalogue (U i)] [∀ i, DecidableEq (U i)]
    {j : ∀ i, U i} (h : Known s j) (e : Enum s U) :
    Known s (fun i => (items (U i)).take ((items (U i)).idxOf (j i))) := by
  have hk := e.keys.take (e.keys.index h.code)
  refine (hk.congr (h := fun i => ((items (U i)).take ((items (U i)).idxOf (j i))).map name)
    ?_).encode
  intro i
  rw [List.map_take,names,idx_map Numbering.inj]

section Fixed
variable {X : Type} [DecidableEq X]

theorem factor_column (l : List X) (M : Matrix X X ℂ) (r c : X) (hc : c ∈ l) :
    factor l M r c = pivot ((l.take (l.idxOf c)).foldl residual M) c r := by
  induction l generalizing M with
  | nil => simp at hc
  | cons x l ih =>
    rw [factor, Matrix.of_apply]
    by_cases h : c = x
    · subst x
      simp
    · rw [ite_eq_right h,List.idxOf_cons_ne _ (Ne.symm h),List.take_succ_cons,List.foldl_cons]
      exact ih _ ((List.mem_cons.mp hc).resolve_left h)

abbrev Grid (X : Type) := X → X → ScalarCode

def eliminate (m : Grid X) (k : X) : Grid X :=
  fun i j => node 2 (m i j) (node 3 (node 3 (m i k) (node 4 (m k k) 0)) (m k j))

def represents (m : Grid X) (M : Matrix X X ℂ) := ∀ i j, value (m i j) = M i j

omit [DecidableEq X] in
theorem represents.step {m : Grid X} {M : Matrix X X ℂ} (h : represents m M) (k : X) :
    represents (eliminate m k) (residual M k) := by
  intro i j
  simp only [eliminate,value_node,applyOp,h i j,h i k,h k k,h k j]
  rfl

omit [DecidableEq X] in
theorem represents.fold {m : Grid X} {M : Matrix X X ℂ} (h : represents m M) (l : List X) :
    represents (l.foldl eliminate m) (l.foldl residual M) := by
  induction l generalizing m M with
  | nil => exact h
  | cons k l ih => exact ih (h.step k)

end Fixed

variable [∀ i, Catalogue (U i)] {m : ∀ i, Grid (U i)} {r c : ∀ i, U i}
  {M : ∀ i, Matrix (U i) (U i) ℂ}

theorem Known.cell (h : Known s m) (e : Enum s U) (hr : Known s r) (hc : Known s c) :
    Track s (fun i => m i (r i) (c i)) := ((h.app e hr).app e hc).code

theorem Known.eliminate (h : Known s m) (e : Enum s U) (hk : Known s c) :
    Known s (fun i => Effective.eliminate (m i) (c i)) := by
  let V := fun z : Σ i, U i => U z.1
  have hm := (h.up U).up V
  have he := (e.up U).up V
  have r := (inner s U).up V
  have q := inner (extend s U) V
  have k := (hk.up U).up V
  apply e.pi
  apply (e.up U).pi
  exact (hm.cell he r q).node 2 (((hm.cell he r k).node 3
    ((hm.cell he k k).node 4 (.const 0))).node 3 (hm.cell he k q))

def MatrixExpr (s : ι → A) {U : ι → Type} [∀ i, Catalogue (U i)]
    (M : ∀ i, Matrix (U i) (U i) ℂ) :=
  ∃ m : ∀ i, Grid (U i), Known s m ∧ ∀ i, represents (m i) (M i)

namespace MatrixExpr

theorem ofEntries (e : Enum s U)
    (h : CExpr (extend s (fun i => U i × U i)) (fun z => M z.1 z.2.1 z.2.2)) :
    MatrixExpr s M := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨fun i r c => a ⟨i,r,c⟩,?_,fun i r c => he ⟨i,r,c⟩⟩
  apply e.pi
  apply (e.up U).pi
  let V := fun z : Σ i, U i => U z.1
  have ht := ((outer s U).up V).pair (((inner s U).up V).pair (inner (extend s U) V)).code
  exact ha.pull (u := fun z : Σ z : Σ i, U i, U z.1 => ⟨z.1.1,z.1.2,z.2⟩) ht

theorem entry (h : MatrixExpr s M) (e : Enum s U) (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => M i (r i) (c i)) := by
  obtain ⟨m,hm,he⟩ := h
  exact ⟨_,hm.cell e hr hc,fun i => he i _ _⟩

theorem reduce (h : MatrixExpr s M) (e : Enum s U) {l : ∀ i, List (U i)} (hl : Known s l) :
    MatrixExpr s (fun i => (l i).foldl residual (M i)) := by
  obtain ⟨m,hm,he⟩ := h
  let V := fun i => Grid (U i)
  let W := fun z : Σ i, V i => U z.1
  have hs := ((inner s V).up W).eliminate ((e.up V).up W) (inner (extend s V) W)
  exact ⟨_,hl.iterate hm (fun _ => eliminate) hs,fun i => (he i).fold _⟩

theorem factorEntry [∀ i, DecidableEq (U i)]
    (h : MatrixExpr s M) (e : Enum s U) (hr : Known s r) (hc : Known s c) :
    CExpr s (fun i => factor (items (U i)) (M i) (r i) (c i)) := by
  have hm := h.reduce e (hc.before e)
  exact ((hm.entry e hr hc).mul (hm.entry e hc hc).pivot.inv).congr
    (fun i => (factor_column _ (M i) _ _ (mem_items (c i))).symm)

end MatrixExpr
end QuantumCapacity.Effective
end
