import QuantumCapacity.Computability.Preparation

/-! Entries of the explicit measurement and of the modular Weyl masks. -/
noncomputable section
namespace QuantumCapacity.Effective
open QGapDesign QGapCompiler
open scoped Classical
set_option synthInstance.maxSize 8000

variable {ι A : Type} [Primcodable A] {s : ι → A}

theorem CExpr.imag : CExpr s (fun _ => Complex.I) := by
  have hi : ZMod.stdAddChar ((1:ℤ) : ZMod 4) = Complex.I := by
    rw [ZMod.stdAddChar_coe]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  exact ((Known.fixed ((1:ℤ) : ZMod 4)).character (.const 4)).congr fun _ => hi

theorem Known.phaseRoot {i : ι → Fin 4} (h : Known s i) :
    CExpr s (fun j => root (i j)) := by
  have ht := Written.ite (h.eq (.fixed 0)) CExpr.one
    (Written.ite (h.eq (.fixed 1)) CExpr.imag
      (Written.ite (h.eq (.fixed 2)) CExpr.one.neg CExpr.imag.neg))
  refine ht.congr fun j => ?_
  generalize i j = k
  fin_cases k <;> simp [root]

section Measurement
variable {C J Y : ι → Type}
  [∀ i, Numbering (C i)] [∀ i, Catalogue (C i)]
  [∀ i, Numbering (J i)] [∀ i, Catalogue (J i)] [∀ i, Fintype (J i)]
  [∀ i, Numbering (Y i)] [∀ i, DecidableEq (Y i)] [∀ i, DecidableEq (J i)]

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
theorem Enum.outcomes [∀ i, Fintype (C i)] (e : Enum s C) (f : Enum s J) :
    Enum s (fun i => Outcome (C i) (J i)) :=
  e.option.prod (e.perm.prod (f.prod (e.arrow (Enum.fixed s (Fin 4)))))

theorem Known.rows (e : Enum s C) (f : Enum s J)
    (u : ∀ i, C i ≃ Y i × J i)
    {o : ∀ i, Outcome (C i) (J i)} {x : ∀ i, C i} {y : ∀ i, Y i}
    (ho : Known s o) (hx : Known s x) (hy : Known s y)
    (hu : Known s (fun i => u i ((o i).2.1 (x i)))) :
    CExpr s (fun i => QGapDesign.rows (u i) (o i) (y i) (x i)) := by
  have hn : Known s (fun i => (none : Option (C i))) := Track.const 0
  have hb := Written.ite (hu.eq (hy.pair ho.snd.snd.fst)) CExpr.one CExpr.zero
  have hh := ((ho.snd.snd.snd.app e hx).phaseRoot).mul (RExpr.nat f.card).inv.sqrt.complex
  have ht := Written.ite (hu.fst.eq hy) hh CExpr.zero
  refine (Written.ite (ho.fst.eq hn) hb ht).congr fun i => ?_
  generalize o i = w
  rcases w with ⟨_|a,σ,j,z⟩ <;> simp [QGapDesign.rows, basisRow, flatRow, scale]
  congr 1

theorem Known.dilation [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, DecidableEq (Outcome (C i) (J i))]
    (e : Enum s C) (f : Enum s J)
    (u : ∀ i, C i ≃ Y i × J i)
    {o : ∀ i, Outcome (C i) (J i)} {x : ∀ i, C i} {y : ∀ i, Y i}
    (ho : Known s o) (hx : Known s x) (hy : Known s y)
    (hu : Known s (fun i => u i ((o i).2.1 (x i)))) :
    CExpr s (fun i => QGapDesign.dilation weight (QGapDesign.rows (u i)) (Fintype.card (J i))
      (o i) (y i) (o i) (x i)) := by
  have hw := (RExpr.nat (e.outcomes f).card).inv
  have hk := (hw.mul (RExpr.nat f.card)).sqrt.complex
  refine (hk.mul (ho.rows e f u hx hy hu)).congr fun i => ?_
  rw [QGapDesign.dilation,ite_eq_left rfl]
  rfl
end Measurement

section Weyl
variable {d : ι → ℕ} [∀ i, NeZero (d i)] {X : ι → Type}
  [∀ i, Numbering (X i)] [∀ i, Catalogue (X i)]
  {a : ∀ i, ZMod (d i)} {b : ∀ i, ZMod (d i)}

theorem Known.weyl {r : ∀ i, QGapCollision.Key (d i)} (h : Known s r)
    (hd : Track s d) (ha : Known s a) (hb : Known s b) :
    CExpr s (fun i => QGapCollision.weyl (r i) (a i) (b i)) :=
  Written.ite (ha.eq (hb.zadd h.fst hd)) ((h.snd.zmul hb hd).character hd) CExpr.zero

theorem Enum.tables (e : Enum s X) (h : Track s d) : Enum s (fun i => Table (X i) (d i)) :=
  (e.arrow ((Enum.zmod h).prod (Enum.zmod h))).prod (e.arrow (Enum.fixed s (ZMod 4)))

theorem Known.channelU {r : ∀ i, Table (X i) (d i)} {x : ∀ i, X i}
    (h : Known s r) (hd : Track s d) (e : Enum s X)
    (hx : Known s x) (ha : Known s a) (hb : Known s b) :
    CExpr s (fun i => QGapCompiler.channelU (r i) (x i) (a i) (b i)) :=
  ((h.snd.app e hx).character (.const 4)).mul ((h.fst.app e hx).weyl hd ha hb)

theorem Enum.tableAmp [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (e : Enum s X) (h : Track s d) (r : ∀ i, Table (X i) (d i)) :
    CExpr s (fun i => QGapCompiler.tableAmp (r i)) :=
  (RExpr.nat (e.tables h).card).inv.sqrt.complex
end Weyl

end QuantumCapacity.Effective
end
