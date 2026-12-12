import QGapReadback

/-!
# Q3 and Q6. A perfect action gives simultaneous legal local data.

The same permutation matches every table entry for a generator. The auxiliary
coloring is fixed before the root identifiers are sampled. Neither the number
of copies nor the identifier alphabet enters the number of auxiliary colors.
-/

open Finset QGap.Resampling QGap.Readback
open scoped Classical
noncomputable section
namespace QGap.Perfect

variable {V G I K T A : Type}

def prefixes [Fintype I] (W : I → Word G) : Finset (Word G) :=
  insert [] (univ.biUnion fun i => (W i).inits.toFinset)

lemma mem_prefixes [Fintype I] {W : I → Word G} {w : Word G} (h : Used W w) :
    w ∈ prefixes W := by
  obtain ⟨i, t, ht⟩ := h
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr
    ((List.mem_inits ..).mpr ⟨t, ht.symm⟩)⟩)

/-- The tables of the readback theorem use only a finite number of slots,
even though prefix colors are defined by a total function on words. -/
instance slotFintype [Fintype I] (W : I → Word G) (g : G) : Fintype (Slot W g) := by
  let enc : Slot W g → ↥(prefixes W) × Bool := fun z =>
    (⟨z.prev, mem_prefixes (used_prev z.active)⟩, z.pos)
  have hinj : Function.Injective enc := by
    rintro ⟨w,b,h⟩ ⟨w',b',h'⟩ e
    have ew : w = w' := congrArg (fun x => x.1.val) e
    have eb : b = b' := congrArg Prod.snd e
    subst w' b'
    rfl
  exact Fintype.ofInjective enc hinj

example [Fintype I] [Fintype G] [Fintype A] (W : I → Word G) :
    Fintype (Table W A) := inferInstance

def edges (π : Action V G) : Equiv.Perm (V × G) where
  toFun e := (π e.2 e.1, e.2)
  invFun e := ((π e.2).symm e.1, e.2)
  left_inv e := by simp
  right_inv e := by simp

def colors (π : Action V G) (c : V → A) (k : V → K) (w : Word G) (v : V) :=
  (k (walk π w v), c (walk π w v))

@[simp] lemma colors_roots (π : Action V G) (c : V → A) (k : V → K) :
    roots (colors π c k) = k := rfl

theorem matching_tables (W : I → Word G) (π : Action V G) (c : V → A)
    (k : V → K) (e : V × G) :
    leftTable W (colors π c k) e = rightTable W (colors π c k) (edges π e) := by
  rcases e with ⟨v,g⟩
  unfold leftTable rightTable
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext z
  rcases z with ⟨w, b, h⟩
  cases b <;> simp [edges, colors, walk_last, step]

abbrev Aux (I : Type) [Fintype I] := Fin (2 * Fintype.card I + 1)

def Separates (W : I → Word G) (π : Action V G) (c : V → A) : Prop :=
  ∀ v i, walk π (W i) v ≠ v → c (walk π (W i) v) ≠ c v

section Color
variable [Fintype I]

private lemma fresh (f : I ⊕ I → Aux I) : ∃ a, ∀ i, f i ≠ a := by
  by_contra! h
  have hle := Fintype.card_le_of_surjective f h
  rw [Fintype.card_sum, Fintype.card_fin] at hle
  omega

private lemma color_set (W : I → Word G) (π : Action V G) (S : Finset V) :
    ∃ c : V → Aux I, ∀ v ∈ S, ∀ i, walk π (W i) v ∈ S →
      walk π (W i) v ≠ v → c (walk π (W i) v) ≠ c v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc⟩ := ih
    let f : I ⊕ I → Aux I := Sum.elim (fun i => c (walk π (W i) a))
      (fun i => c ((walk π (W i)).symm a))
    obtain ⟨z,hz⟩ := fresh f
    refine ⟨fun x => if x = a then z else c x, ?_⟩
    intro v hv i hw hn
    by_cases h : v = a
    · subst v
      simp only [ite_eq_right hn]
      exact hz (.inl i)
    · simp only [ite_eq_right h]
      by_cases h' : walk π (W i) v = a
      · rw [ite_eq_left h']
        have hback : c ((walk π (W i)).symm a) ≠ z := hz (.inr i)
        rw [← h', Equiv.symm_apply_apply] at hback
        exact hback.symm
      · rw [ite_eq_right h']
        exact hc v ((mem_insert.mp hv).resolve_left h) i
          ((mem_insert.mp hw).resolve_left h') hn

theorem auxiliary [Fintype V] (W : I → Word G) (π : Action V G) :
    ∃ c : V → Aux I, Separates W π c := by
  obtain ⟨c,hc⟩ := color_set W π univ
  exact ⟨c, fun v i => hc v (mem_univ _) i (mem_univ _)⟩

end Color

theorem reported_eq {W : I → Word G} {π : Action V G} {c : V → A}
    (hc : Separates W π c) (k : V → K) (v : V) :
    reported W (colors π c k) v = actual W π v := by
  funext i
  apply congrArg bit
  apply propext
  constructor
  · intro h
    exact by_contra fun hne => hc v i hne (congrArg Prod.snd h)
  · intro h
    simp [colors, walk, h]

def Passes [Fintype T] (W : I → Word G) (test : T → (I → Bool) → Prop)
    (μ : Law T) (π : Action V G) : Prop :=
  ∀ t, 0 < μ.mass t → ∀ v, test t (actual W π v)

theorem passes_of_zero [Fintype T] [Fintype V] [Nonempty V] {W : I → Word G}
    {test : T → (I → Bool) → Prop} {μ : Law T} {π : Action V G}
    (h : rejection W test μ π = 0) : Passes W test μ π := by
  have hv : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold rejection E at h
  have hs := (div_eq_zero_iff.mp h).resolve_right hv
  intro t ht v
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (μ.nonneg j)
    (sum_nonneg fun _ _ => bad_nn _))).mp hs t (mem_univ t)
  have hzero := (sum_eq_zero_iff_of_nonneg (fun _ _ => bad_nn _)).mp
    ((mul_eq_zero.mp hz).resolve_left ht.ne') v (mem_univ v)
  by_contra hbad
  rw [bad_false hbad] at hzero
  exact one_ne_zero hzero

def copies (H : ℕ) (π : Action V G) : Action (V × Fin H) G :=
  fun g => Equiv.prodCongr (π g) (Equiv.refl _)

theorem walk_copies (H : ℕ) (π : Action V G) (w : Word G) (v : V) (j : Fin H) :
    walk (copies H π) w (v,j) = (walk π w v, j) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨g,b⟩
    cases b <;> simp [walk, ih, step, copies, Equiv.prodCongr]

theorem copies_pass [Fintype T] {W : I → Word G} {test : T → (I → Bool) → Prop}
    {μ : Law T} {π : Action V G} (h : Passes W test μ π) (H : ℕ) :
    Passes W test μ (copies H π) := by
  rintro t ht ⟨v,j⟩
  have he : actual W (copies H π) (v,j) = actual W π v := by
    funext i
    simp [actual, walk_copies]
  rw [he]
  exact h t ht v

#print axioms auxiliary
#print axioms matching_tables
#print axioms reported_eq
#print axioms passes_of_zero
#print axioms copies_pass
end QGap.Perfect
