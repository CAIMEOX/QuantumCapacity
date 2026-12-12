import QuantumCapacity.Computability.Predicates
import QGapHash

/-! Modular arithmetic and action of a binary matrix. This supplies the
same bit convention for selecting and later using the hash. -/
namespace QuantumCapacity.Effective
open QGapHash
open scoped Classical
variable {ι A : Type} [Primcodable A] {s : ι → A}
  {I J : ι → Type} [∀ i, Numbering (I i)] [∀ i, Catalogue (I i)]
  [∀ i, Fintype (I i)] [∀ i, Numbering (J i)] [∀ i, Catalogue (J i)]
  {n k : ι → ℕ} [∀ i, NeZero (n i)] {x y : ∀ i, ZMod (n i)}

theorem Known.fixed {X : Type} [Numbering X] (x : X) :
    Known s (fun _ => x) := Track.const (name x)

theorem Track.zcast (h : Track s k) (hn : Track s n) :
    Known s (fun i => (k i : ZMod (n i))) := by
  refine (h.mod hn).congr (fun i => ?_)
  exact (ZMod.val_natCast (n i) (k i)).symm

theorem Known.zadd (h : Known s x) (k : Known s y) (hn : Track s n) :
    Known s (fun i => x i + y i) :=
  ((h.zval.add k.zval).mod hn).congr (fun i => (ZMod.val_add (x i) (y i)).symm)

theorem Known.zmul (h : Known s x) (k : Known s y) (hn : Track s n) :
    Known s (fun i => x i * y i) :=
  ((h.zval.mul k.zval).mod hn).congr (fun i => (ZMod.val_mul (x i) (y i)).symm)

theorem Enum.zsum (e : Enum s I) (hn : Track s n) {f : ∀ i, I i → ZMod (n i)}
    (h : Known (extend s I) (fun z => f z.1 z.2)) :
    Known s (fun i => ∑ a, f i a) := by
  have hm := e.addUp (f := fun i j => (f i j).val) h.zval
  exact (hm.zcast hn).congr fun i => by simp [Nat.cast_sum]

omit [∀ i, Fintype (I i)] in
theorem Enum.bits (e : Enum s I) : Enum s (fun i => Bits (I i)) :=
  e.arrow (Enum.fixed s Bit)

theorem Known.applyCode {M : ∀ i, Code (I i) (J i)} {b : ∀ i, Bits (I i)}
    (hm : Known s M) (hb : Known s b) (hi : Enum s I) (hj : Enum s J) :
    Known s (fun i => QGapHash.applyCode (M i) (b i)) := by
  have he (i : ι) : QGapHash.applyCode (M i) (b i) =
      fun y => ∑ a, b i a * M i a y := by
    ext y
    simp [QGapHash.applyCode,Finset.sum_apply]
  refine Known.congr (x := fun i y => ∑ a, b i a * M i a y) ?_ fun i => (he i).symm
  apply hj.pi
  let U := fun z : Σ i, J i => I z.1
  have hv := inner (extend s J) U
  have he := (hi.up J).up U
  have hx := ((hb.up J).up U).app he hv
  have hy := (((hm.up J).up U).app he hv).app ((hj.up J).up U) ((inner s J).up U)
  exact (hi.up J).zsum (n := fun _ => 2) (.const 2)
    (f := fun z a => b z.1 a * M z.1 a z.2) (hx.zmul hy (.const 2))

/- First successful name in a reproducible enumeration. Only the proof
identifies the abstract object. The program outputs the name itself. -/
omit [∀ i, Fintype (I i)] in
theorem Enum.find (e : Enum s I) {P : ∀ i, I i → Prop}
    (h : Decides (extend s I) (fun z => P z.1 z.2)) (ex : ∀ i, ∃ x, P i x) :
    ∃ x : ∀ i, I i, Known s x ∧ ∀ i, P i (x i) := by
  have ht := (e.filter h).read (Track.const 0) 0
  have he (i : ι) : ∃ x, P i x ∧ name x = (filtered (I i) (P i)).getD 0 0 := by
    obtain ⟨y,hy⟩ := ex i
    have hm := (filtered_iff (A := I i) (p := P i) (i := name y)).mpr ⟨y,hy,rfl⟩
    rw [← filtered_iff]
    cases hs : filtered (I i) (P i) with
    | nil => simp [hs] at hm
    | cons a l => simp
  choose x hx hname using he
  exact ⟨x,ht.congr (fun i => (hname i).symm),hx⟩

end QuantumCapacity.Effective
