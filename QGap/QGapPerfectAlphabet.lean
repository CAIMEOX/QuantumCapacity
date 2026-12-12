import QGapPerfectCertified
import QGapLetterData

/-!
# The finite physical alphabet

Only the colors of used prefixes occur in the alphabet. The local tests
restrict those colors alone. The two input bits and the two representative
seeds are otherwise free and may have an arbitrary joint distribution.
-/
open Finset QGap.Resampling QGap.Readback QGap.Perfect QGap.Letter
open scoped Classical
noncomputable section

namespace QGap.Perfect
variable {V G I C : Type} [Fintype I] (W : I → Word G)

abbrev Paint (W : I → Word G) (C : Type) := ↥(prefixes W) → C

def readPaint (z : Paint W C) (w : Word G) : C :=
  if h : w ∈ prefixes W then z ⟨w,h⟩ else z ⟨[],mem_insert_self ..⟩

def trim (L : Word G → V → C) (v : V) : Paint W C := fun w => L w.1 v

lemma restore (L : Word G → V → C) (v : V) {w : Word G} (hw : w ∈ prefixes W) :
    readPaint W (trim W L v) w = L w v := by
  simp [readPaint,trim,hw]

lemma trim_report (L : Word G → V → C) (v : V) (i : I) :
    readPaint W (trim W L v) (W i) = L (W i) v :=
  restore W L v (mem_prefixes ⟨i,[],by simp⟩)

lemma trim_root (L : Word G → V → C) (v : V) :
    readPaint W (trim W L v) [] = L [] v := restore W L v (mem_insert_self ..)

lemma trim_left {S : Type} (L : Word G → V → C) (a : S → V) (i : S) (g : G) :
    leftTable W (fun w s => readPaint W (trim W L (a s)) w) (i,g) =
      leftTable W L (a i,g) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext z
  exact if_congr Iff.rfl (restore W L (a i) (mem_prefixes z.active))
      (restore W L (a i) (mem_prefixes (used_prev z.active)))

lemma trim_right {S : Type} (L : Word G → V → C) (a : S → V) (i : S) (g : G) :
    rightTable W (fun w s => readPaint W (trim W L (a s)) w) (i,g) =
      rightTable W L (a i,g) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext z
  exact if_congr Iff.rfl (restore W L (a i) (mem_prefixes (used_prev z.active)))
    (restore W L (a i) (mem_prefixes z.active))

end QGap.Perfect

namespace QGap.Small.Plan
variable (a : Plan) {G I T : Type} [Fintype G] [Fintype I] [Fintype T]
    (H : ℕ) (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)

abbrev Color (I : Type) [Fintype I] := Bits a.k × Aux I

def Legal (z : Paint W (a.Color I)) : Prop :=
  ∀ t, 0 < μ.mass t →
    test t (fun i => bit (readPaint W z (W i) = readPaint W z []))

abbrev Node := {z : Paint W (a.Color I) // a.Legal W test μ z}

abbrev Alpha := (Fin H → a.Node W test μ) × (Fin H × G → Bool × Bool × Seed × Seed)

example : Fintype (a.Alpha H W test μ) := inferInstance

variable {H W test μ}

def parse (x : a.Alpha H W test μ) (w : Word G) (j : Fin H) : a.Color I :=
  readPaint W (x.1 j).1 w

def letters (hdim : Fintype.card G = a.d) (M : a.Code H) (W : I → Word G)
    (test : T → (I → Bool) → Prop) (μ : Law T) :
    Data (a.Alpha H W test μ) (Fin H) G (Bits a.k) (QGapHash.Bits (Fin (a.hash H))) where
  Xbit x i := (x.2 i).1
  Ybit x i := (x.2 i).2.1
  u x i := rep (leftTable W (a.parse x) i) (x.2 i).2.2.1
  v x i := rep (rightTable W (a.parse x) i) (x.2 i).2.2.2
  root x j := (a.parse x [] j).1
  hash b := QGapHash.applyCode M (fun i => bitRecode (b (a.slots hdim H i)))
  u_mem _ _ := rep_range _ _
  v_mem _ _ := rep_range _ _

def Fits (W : I → Word G) : Prop :=
  Fintype.card G = a.d ∧ Fintype.card I = a.L ∧ totalLength W = a.W ∧
    ∀ (b c : Table W (a.Color I)) (s t : Seed),
      rep b s ≠ rep c t → (a.Δ:ℝ) ≤ |(rep b s:ℝ) - (rep c t:ℝ)|

/-- Choose the spacing after k but before H or the action. -/
theorem fits_exists [Nonempty G] (W : I → Word G) {g : ℚ} (hg : 0 < g) :
    ∃ a : Plan, a.g = g ∧ a.Fits W := by
  obtain ⟨δ,hδ,hs⟩ := table_spacing W (bits (Fintype.card I) g)
  exact ⟨⟨Fintype.card G,Fintype.card I,totalLength W,g,δ,Fintype.card_pos,hg,hδ⟩,
    rfl,rfl,rfl,rfl,hs⟩

#print axioms fits_exists
#print axioms letters
end QGap.Small.Plan
