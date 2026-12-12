import QGapRelSSA
import QGapCompilerSpectral
import QGapFlagBridgeSSA

/-!
# Tracing coordinates and resetting to the pure zero state

All basis vectors are indexed by maps to Fin 2. A reduced basis is
identified with the vectors that vanish outside the indicated mask.
This accounts for the padded registers used in Q4 and Q5.
-/
noncomputable section
open Finset Matrix QGap.Activity QGapRel QGapNoise
open QGapCompiler (vn bits)
open scoped ComplexOrder
namespace QGap.Reset

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W]

lemma physical_pos {M : State I} (h : Physical M) : (complexify M).PosSemidef := by
  obtain ⟨T, ht, P, a, _, hv⟩ := h
  let k := fun t => Matrix.of fun i (_ : Unit) => (a t i : ℂ)
  have he : complexify M = ∑ t, (P.p t : ℂ) • (k t * (k t)ᴴ) := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    simp [complexify,hv,Law.E,Law.raw,k,Matrix.mul_apply,Complex.ofReal_sum]
  rw [he]
  exact QGapFee.sum_pos _ (fun t => (posSemidef_self_mul_conjTranspose _).smul
    (Complex.nonneg_iff.mpr ⟨P.nn t,rfl⟩)) _

abbrev At (A : Finset I) := {z : Basis I // ∀ i, i ∉ A → z i = 0}

def restrictTo (A : Finset I) (r : Basis I) : At A :=
  ⟨fun i => if i ∈ A then r i else 0, fun _ hi => ite_eq_right hi⟩

omit [Fintype I] in
def glue {A B D : Finset I} (hd : A ∪ B = D) (a : At A) (b : At B) : At D :=
  ⟨patch A a.1 b.1, fun i h => by
    rw [← hd,mem_union] at h
    rw [patch, ite_eq_right (not_or.mp h).1]
    exact b.2 i (not_or.mp h).2⟩

def split {A B D : Finset I} (hd : A ∪ B = D) (hs : Disjoint A B) :
    At A × At B ≃ At D where
  toFun p := glue hd p.1 p.2
  invFun z := (restrictTo A z.1,restrictTo B z.1)
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · by_cases hi : i ∈ A
      · simp [restrictTo,glue,patch,hi]
      · simp [restrictTo,hi,p.1.2 i hi]
    by_cases hi : i ∈ B
    · have h := (Finset.disjoint_left.mp hs)
      have hn : i ∉ A := fun hx => h hx hi
      simp [restrictTo,glue,patch,hi,hn]
    simp [restrictTo,hi,p.2.2 i hi]
  right_inv z := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ A
    · simp [restrictTo,glue,patch,hi]
    by_cases hj : i ∈ B
    · simp [restrictTo,glue,patch,hi,hj]
    have hn : i ∉ D := by rw [← hd,mem_union]; exact not_or.mpr ⟨hi,hj⟩
    simp [restrictTo,glue,patch,hi,hj,z.2 i hn]

def red (A : Finset I) (M : State I) : Matrix (At A) (At A) ℂ :=
  (complexify (reset A M)).submatrix Subtype.val Subtype.val

lemma red_pos (A : Finset I) {M : State I} (h : Admissible M) : (red A M).PosSemidef :=
  (physical_pos (h.2 A)).submatrix _

lemma red_vn (A : Finset I) {M : State I} (h : Admissible M) :
    vn (red A M) = vn (complexify (reset A M)) := by
  refine QGapFee.vn_cut (Subtype.val : At A → Basis I) Subtype.val_injective _
    (physical_pos (h.2 A)) ?_
  intro r c hn
  have both (i : I) (hi : i ∉ A) : r i = 0 ∧ c i = 0 := by
    by_contra hc
    have ht (z : Basis I) : Activity.factor A r c z = 0 := by
      unfold Activity.factor
      exact prod_eq_zero (mem_univ i) (by simp [hi,vac,hc])
    exact hn (by simp [complexify,reset,ht])
  exact ⟨⟨⟨r,fun i hi => (both i hi).1⟩,rfl⟩,
    ⟨⟨c,fun i hi => (both i hi).2⟩,rfl⟩⟩

lemma red_entry (A : Finset I) (M : State I) (r c : At A) :
    red A M r c = ∑ z : At Aᶜ, complexify M (patch A r.1 z.1) (patch A c.1 z.1) := by
  let P := fun z : Basis I => ∀ i, i ∉ Aᶜ → z i = 0
  have hf (z : Basis I) : Activity.factor A r.1 c.1 z = if P z then 1 else 0 := by
    split
    next hz =>
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ A
      · have h := hz i (by simpa)
        simp [vac,hi,h]
      · simp [vac,hi,r.2 i hi,c.2 i hi]
    next hz =>
      unfold P at hz
      push Not at hz
      obtain ⟨i,hi,hne⟩ := hz
      apply prod_eq_zero (mem_univ i)
      simp [vac,show i ∈ A by simpa using hi,hne]
  have hr : (∑ z ∈ univ.filter P, complexify M (patch A r.1 z) (patch A c.1 z)) =
      ∑ z : At Aᶜ, complexify M (patch A r.1 z.1) (patch A c.1 z.1) :=
    sum_subtype _ (fun z => by simp [P]) _
  rw [← hr,sum_filter]
  simp only [red,Matrix.submatrix_apply,complexify,Matrix.map_apply,reset,Matrix.of_apply,
    hf,ite_mul,one_mul,zero_mul,Complex.ofReal_sum]
  apply sum_congr rfl
  intro z _
  split <;> simp

lemma trace_of_more {A T D : Finset I} (h : T ∪ A = D) (hd : Disjoint T A)
    (M : State I) (r c : At A) :
    red A M r c = ∑ t : At T, red D M (glue h t r) (glue h t c) := by
  have hm : T ∪ Dᶜ = Aᶜ := by
    rw [← h]
    ext i
    have hx : i ∈ T → i ∉ A := fun ht => Finset.disjoint_left.mp hd ht
    simp only [mem_union,mem_compl]
    tauto
  have hs : Disjoint T Dᶜ := by
    rw [← h]
    exact Finset.disjoint_left.mpr fun i ht hc => mem_compl.mp hc (mem_union_left _ ht)
  let e := split hm hs
  have he (a : At A) (t : At T) (y : At Dᶜ) :
      patch A a.1 (e (t,y)).1 = patch D (glue h t a).1 y.1 := by
    funext i
    have hi : i ∈ D ↔ i ∈ T ∨ i ∈ A := by rw [← h, mem_union]
    by_cases ht : i ∈ T
    · have hn : i ∉ A := Finset.disjoint_left.mp hd ht
      simp [e,split,glue,patch,ht,hn,hi]
    simp [e,split,glue,patch,ht,hi]
  rw [red_entry,← e.sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun t _ => by
    simp only [he,red_entry]

lemma red_mean (A : Finset I) (P : Law W) (M : W → State I) (r c : At A) :
    red A (average P M) r c = ∑ w, (P.p w : ℂ) * red A (M w) r c := by
  simp only [red_entry,complexify,Matrix.map_apply,average,Matrix.of_apply,Law.E,Law.raw,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  exact sum_comm

#print axioms red_vn
#print axioms trace_of_more
end QGap.Reset
