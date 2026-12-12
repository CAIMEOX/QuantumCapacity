import QGapFourthBridgeLaw

/-!
# Exact conditional means for the old and refined records

The sample used for the fourth moment has two noise vectors. The predictor
instead uses the original one-vector model on the combined sample. The
test identities below prove this is the actual conditional expectation.
-/
open Finset QGapMasks QGapFourth
noncomputable section

namespace QGapNoise
variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι] [Fintype α]

omit [Fintype Ω] in
lemma Obs.eq_iff (Z : Obs Ω) {w u : Ω} : Z.cell w = Z.cell u ↔ u ∈ Z.cell w :=
  ⟨fun h => h.symm ▸ Z.mem u,fun h => (Z.same _ _ h).symm⟩

omit [Fintype Ω] [Fintype ι] in
lemma masked_iff (S : Finset ι) (x : ι → Ω → Bool) (w u : Ω) :
    Data.masked S (fun i => val (x i) w) = Data.masked S (fun i => val (x i) u) ↔
    ∀ i ∈ S, x i u = x i w := by
  constructor
  · intro h i hi
    have hv := congrFun h i
    simp only [Data.masked,hi,ite_true,val] at hv
    cases hw : x i w <;> cases hu : x i u <;> simp_all [spin] <;> linarith
  · intro h
    funext i
    by_cases hi : i ∈ S
    · simp [Data.masked,hi,val,h i hi]
    simp [Data.masked,hi]

lemma Model.record_eq (M : Model ι Ω) (a b : Finset ι) (w u : Model.Space ι Ω) :
    (M.Z a b).cell w = (M.Z a b).cell u ↔
    M.initial.cell w.1 = M.initial.cell u.1 ∧
    (∀ i ∈ a, M.x i u = M.x i w) ∧ (∀ j ∈ b, M.v j u = M.v j w) := by
  rw [Obs.eq_iff,Obs.eq_iff]
  simp [Model.Z]

namespace Flagged

abbrev Fresh (ι α Ω : Type*) := Sample ι α Ω × Bits ι
def obs0 (u : Fresh ι α Ω) := update u.1.2.2.2.1 u.1.2.2.2.2 u.2

variable (D : Flagged ι α Ω)

omit [Fintype ι] in
lemma visible (f : α) (J S T : Finset ι) (w : Model.Space ι Ω) (t : Bits ι) :
    (D.data f S T J w).visible (signs t) =
      fun j => val ((D.branch f).v j) (update T w t) := by
  funext j
  simp only [Data.visible,data,Model.v_val,update,splice,signs]
  split <;> rfl

omit [Fintype ι] in
lemma old_eq (f : α) (J S T : Finset ι) (w : Model.Space ι Ω) (t : Bits ι) :
    (D.data f S T J w).old (signs t) =
      ((f,(D.branch f).initial.cell (update T w t).1),J,
        Data.masked J (fun i => val ((D.branch f).v i) (update T w t))) := by
  rw [Data.old,D.visible]
  rfl

omit [Fintype ι] in
lemma rich_eq (i : ι) (f : α) (J S T : Finset ι) (w : Model.Space ι Ω) (t : Bits ι) :
    (D.data f S T J w).richer i (signs t) =
      ((D.data f S T J w).old (signs t),S,T,
        Data.masked (S.erase i) (fun j => val ((D.branch f).x j) (update T w t)),
        Data.masked T (fun j => val ((D.branch f).v j) (update T w t))) := by
  have hv : Data.masked T (D.data f S T J w).V₀ =
      Data.masked T (fun j => val ((D.branch f).v j) (update T w t)) := by
    rw [← D.visible f J S]
    funext j
    by_cases hj : j ∈ T <;> simp [Data.masked,Data.visible,data,hj]
  rw [Data.richer]
  change (_,S,T,_,Data.masked T _) = _
  rw [hv]
  rfl

lemma old_same (f : α) (J S T S' T' : Finset ι) (w u : Model.Space ι Ω) (t t' : Bits ι) :
    (D.data f S T J w).old (signs t) = (D.data f S' T' J u).old (signs t') ↔
    ((D.branch f).Z ∅ J).cell (update T w t) =
      ((D.branch f).Z ∅ J).cell (update T' u t') := by
  simp [D.old_eq,masked_iff,Model.record_eq]

lemma rich_same (i : ι) (f : α) (J S T : Finset ι) (w u : Model.Space ι Ω) (t t' : Bits ι) :
    (D.data f S T J w).richer i (signs t) = (D.data f S T J u).richer i (signs t') ↔
    ((D.branch f).Z (S.erase i) (J ∪ T)).cell (update T w t) =
      ((D.branch f).Z (S.erase i) (J ∪ T)).cell (update T u t') := by
  rw [D.rich_eq,D.rich_eq]
  simp [D.old_same,masked_iff,Model.record_eq,or_imp,forall_and]
  tauto

def a₀ (_i : ι) (_J _S _T : Finset ι) : Finset ι := ∅
def b₀ (_i : ι) (J _S _T : Finset ι) := J
def a₁ (i : ι) (_J S _T : Finset ι) := S.erase i
def b₁ (_i : ι) (J _S T : Finset ι) := J ∪ T

abbrev MaskChoice (ι : Type*) := ι → Finset ι → Finset ι → Finset ι → Finset ι

def guess (a b : MaskChoice ι) (v : ι × Fresh ι α Ω) :=
  let M := D.branch v.2.1.1
  let J := v.2.1.2.1
  let S := v.2.1.2.2.1
  let T := v.2.1.2.2.2.1
  M.P.bias ((M.Z (a v.1 J S T) (b v.1 J S T)).cell (obs0 v.2)) (M.x v.1)

def m := D.guess a₀ b₀
def n := D.guess a₁ b₁

variable (p : Draw ι α)

lemma test_at (i : ι) (f : α) (T a b : Finset ι)
    (h : Model.Space ι Ω → Bits ι → ℝ)
    (hh : ∀ w u t t', ((D.branch f).Z a b).cell (update T w t) =
      ((D.branch f).Z a b).cell (update T u t') → h w t = h u t') :
    (D.branch f).P.E (fun w => D.noise.E (fun t =>
      (D.branch f).P.bias (((D.branch f).Z a b).cell (update T w t))
        ((D.branch f).x i) * h w t)) =
    (D.branch f).P.E (fun w => D.noise.E (fun t => val ((D.branch f).x i) w * h w t)) := by
  let k := fun w => h w w.2
  have hk (w t) : h w t = k (update T w t) := hh _ _ _ _ (by rw [update_self])
  let M := D.branch f
  let Z := M.Z a b
  let X := val (M.x i)
  have test : M.P.E (fun w => M.P.bias (Z.cell w) (M.x i) * k w) =
      M.P.E (fun w => X w * k w) := by
    apply M.P.test Z X k
    intro w u hu
    apply hh
    rw [update_self,update_self]
    exact (Z.same w u hu).symm
  simp_rw [hk]
  rw [D.refresh f T (fun w => M.P.bias (Z.cell w) (M.x i) * k w)]
  exact test.trans (D.refresh f T (fun w => X w * k w)).symm

lemma mean_rule {κ : Type*} (i : ι) (a b : MaskChoice ι) (R : Fresh ι α Ω → κ)
    (hknown : ∀ u v, R u = R v → D.guess a b (i,u) = D.guess a b (i,v))
    (hsame : ∀ f J S T w u t t',
      ((D.branch f).Z (a i J S T) (b i J S T)).cell (update T w t) =
        ((D.branch f).Z (a i J S T) (b i J S T)).cell (update T u t') →
      R ((f,J,S,T,w),t) = R ((f,J,S,T,u),t')) :
    ((D.P p).prod D.noise).IsMean R (fun u => (D.atom u.1).X i)
      (fun u => D.guess a b (i,u)) := by
  refine ⟨hknown,?_⟩
  intro g hg
  rw [QGapFourth.Law.prodE,QGapFourth.Law.prodE,P_E,P_E]
  refine D.W.E_congr fun f _ => ev_congr fun J => ?_
  unfold joint
  apply congrArg (mixed univ p.ρ)
  funext S
  apply congrArg (mixed univ p.ρ)
  funext T
  exact D.test_at i f T (a i J S T) (b i J S T) (fun w t => g ((f,J,S,T,w),t))
    (fun w u t t' he => hg _ _ (hsame f J S T w u t t' he))

theorem old_mean : OldMean (D.P p) D.noise D.atom signs D.m := by
  intro i
  refine D.mean_rule p i a₀ b₀ _ ?_ ?_
  · rintro ⟨⟨f,J,S,T,w⟩,t⟩ ⟨⟨f',J',S',T',u⟩,t'⟩ he
    change (D.data f S T J w).old (signs t) = (D.data f' S' T' J' u).old (signs t') at he
    have e := he
    simp only [D.old_eq,Prod.mk.injEq] at e
    obtain ⟨⟨rfl,_⟩,rfl,_⟩ := e
    rw [D.old_same] at he
    simp only [guess,a₀,b₀,obs0,he]
  · exact fun f J S T w u t t' h => (D.old_same f J S T S T w u t t').mpr h

theorem rich_mean : RichMean (D.P p) D.noise D.atom signs D.n := by
  intro i
  refine D.mean_rule p i a₁ b₁ _ ?_ ?_
  · rintro ⟨⟨f,J,S,T,w⟩,t⟩ ⟨⟨f',J',S',T',u⟩,t'⟩ he
    change (D.data f S T J w).richer i (signs t) =
      (D.data f' S' T' J' u).richer i (signs t') at he
    have e := he
    simp only [D.rich_eq,D.old_eq,Prod.mk.injEq] at e
    obtain ⟨⟨⟨rfl,_⟩,rfl,_⟩,rfl,rfl,_⟩ := e
    rw [D.rich_same] at he
    simp only [guess,a₁,b₁,obs0,he]
  · exact fun f J S T w u t t' h => (D.rich_same i f J S T w u t t').mpr h

#print axioms refresh
#print axioms old_mean
#print axioms rich_mean

end Flagged
end QGapNoise
