import QGapPerfectTables
import QGapPerfectLaw

/-!
# Perfect finite actions yield an input law for the physical flags

The generator order and vertex numbering are arbitrary. The auxiliary
coloring is fixed once for the entire law. Each outcome determines legal
letters, so the source can be pushed forward to the finite input alphabet.
-/

open Finset QGap.Resampling QGap.Readback QGap.FlagBridge
open scoped Classical
noncomputable section
namespace QGap.Perfect

abbrev Bits (k : ℕ) := Fin k → Bool
abbrev Inputs (V G : Type) (k : ℕ) := Source (V → Bits k) (V × G)

variable {V G I T : Type} [Fintype I]

def labels (π : Action V G) (c : V → Aux I) {k : ℕ} (w : Inputs V G k) :=
  colors π c w.1

def semantic (W : I → Word G) (π : Action V G) (c : V → Aux I) (k : ℕ)
    (r : V → Bits k) := leftTable W (colors π c r)

lemma roots_uniform [Fintype V] [DecidableEq V] {k : ℕ} (r : V → Bits k) :
    (uniform (V → Bits k)).mass r = ∏ _ : V, ∏ _ : Fin k, (1/2 : ℝ) := by
  simp [uniform, Bits]

section
variable [Fintype V] [DecidableEq V] [Fintype G] [LinearOrder (V × G)]
  (l : Levels) (W : I → Word G) (π : Action V G) (c : V → Aux I) (k : ℕ)

-- Use the same equality test as the generic experiment in the finite products.
local instance (priority := high) localEq : DecidableEq (V × G) :=
  (inferInstance : LinearOrder (V × G)).toDecidableEq

def honest := experiment l (edges π) (semantic W π c k)

lemma honest_left (w : Inputs V G k) (i : V × G) :
    (honest l W π c k).u w i = rep (leftTable W (labels π c w) i) (w.2.2 i) := rfl

lemma honest_right (w : Inputs V G k) (j : V × G) :
    (honest l W π c k).v w j =
    rep (rightTable W (labels π c w) j) (w.2.2 ((edges π).symm j)) := by
  have h := matching_tables W π c w.1 ((edges π).symm j)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (fun a => rep a (w.2.2 ((edges π).symm j))) h

theorem honest_decodes (w : Inputs V G k) :
    Decodes W (labels π c w) ((honest l W π c k).u w) ((honest l W π c k).v w) := by
  intro i j h
  rw [honest_left, honest_right] at h
  exact rep_decode h

/-- The minimum spacing is chosen from the table alphabet alone, independently
of the vertices, action, or number of physical calls. -/
theorem table_spacing (W : I → Word G) (k : ℕ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ (a b : Table W (Bits k × Aux I)) (s r : Seed),
      rep a s ≠ rep b r → (δ : ℝ) ≤ |(rep a s : ℝ) - (rep b r : ℝ)| := by
  obtain ⟨δ,hδ,hd⟩ := separation (Table W (Bits k × Aux I))
  exact ⟨δ,hδ,fun a b s r h => by exact_mod_cast hd a b s r h⟩

variable [Fintype T] (test : T → (I → Bool) → Prop) (μ : Law T)

/-- A single input law with the readback properties and the full conditional
law of the root vector and the X vector for every physical flag string. -/
structure Good (c : V → Aux I) : Prop where
  sep : Separates W π c
  legal : ∀ (w : Inputs V G k) t, 0 < μ.mass t → ∀ v, test t (reported W (labels π c w) v)
  root : ∀ w : Inputs V G k, roots (labels π c w) = w.1
  decode : ∀ w, Decodes W (labels π c w) ((honest l W π c k).u w) ((honest l W π c k).v w)
  matched : ∀ w i, (honest l W π c k).v w (edges π i) = (honest l W π c k).u w i
  permuted : ∀ w i, (honest l W π c k).Y w (edges π i) = (honest l W π c k).X w i
  flags : ∀ f, (honest l W π c k).W.p f = common (edges π) f
  given : ∀ f r x, (∑ s, ((honest l W π c k).given f).p (r,x,s)) =
    (∏ _ : V, ∏ _ : Fin k, (1/2 : ℝ)) * ∏ _ : V × G, (1/2 : ℝ)

theorem perfect (h : Passes W test μ π) : ∃ c, Good l W π k test μ c := by
  obtain ⟨c,hc⟩ := auxiliary W π
  refine ⟨c,hc,?_,fun _ => rfl,honest_decodes l W π c k,
    v_matched l (edges π) (semantic W π c k), Y_matched l (edges π) (semantic W π c k),
    W_common l (edges π) (semantic W π c k),?_⟩
  · intro w t ht v
    unfold labels
    rw [reported_eq hc]
    exact h t ht v
  · intro f r x
    unfold honest
    rw [given_atom, roots_uniform, fair_mass]

end

/-- Starting from zero rejection, use exactly `card V` physical calls, with
one disjoint copy for each of the `H` positions packed into a call. -/
theorem perfect_packed [Fintype V] [Nonempty V] [DecidableEq V] [Fintype G] [Fintype T]
    (l : Levels) (W : I → Word G) (π : Action V G) (k H : ℕ)
    [LinearOrder ((V × Fin H) × G)] (test : T → (I → Bool) → Prop) (μ : Law T)
    (h : rejection W test μ π = 0) :
    Fintype.card ((V × Fin H) × G) = Fintype.card V * H * Fintype.card G ∧
    ∃ c, Good l W (copies H π) k test μ c := by
  exact ⟨by simp, perfect l W _ k test μ (copies_pass (passes_of_zero h) H)⟩

#print axioms table_spacing
#print axioms honest_left
#print axioms honest_right
#print axioms perfect
#print axioms perfect_packed
end QGap.Perfect
