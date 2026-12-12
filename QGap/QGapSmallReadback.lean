import QGapSmallThresholds
import QGapActivityCaps
import QGapFlagBridge

/-!
# Uniform rejection gap on the original weak-signal experiment

The experiment can have any finite sample space. In particular, its
support is not required to have a lower bound on positive probabilities.
The score uses explicit mixtures and a single entropy cap for the pair
of the key and the hash. The probe carries the entropy principles.
-/

open Real QGap.Resampling QGap.Readback QGap.FlagBridge
noncomputable section
namespace QGap.Small.Plan
variable (a : Plan) {ι Ω : Type} [LinearOrder ι] [Fintype ι] [Fintype Ω]
  (e : Experiment ι Ω)

/-- The particular probe from the arithmetic choices. -/
def probe (hτ : e.τ = a.τ) (laws : Activity.Principles (ι ⊕ ι)) :
    Experiment.Probe e where
  H := laws
  t := a.t
  u := a.u
  β := β a.x
  ht := a.pair.2.1
  ht' := (a.pair.2.2.1.trans a.pair.2.2.2.1).le
  hu := a.pair.2.1.trans a.pair.2.2.1
  hu' := a.pair.2.2.2.1
  hb := ⟨a.tiny.hβ.1,a.tiny.hβ.2.trans (a.tiny.hsmall.trans (by norm_num))⟩
  hτ := hτ.symm ▸ a.τ_bounds.1

private theorem exact_constants (hg : e.γ = γ a.x) (hr : e.ρ = ρ a.x) :
    e.rem (δ a.x) = remainder a.x ∧
    e.fourthError (δ a.x) (β a.x) = weightedError a.x ∧
    e.uniformError (δ a.x) (β a.x) = enlarged a.x := by
  have hc : e.D.C = C a.x := by
    change 1 - QGapNoise.bh e.γ / log 2 = _
    rw [hg]
    rfl
  simp only [Experiment.rem,Experiment.fourthError,Experiment.uniformError,
    Experiment.error,Experiment.δ₀,Experiment.K,hg,hr,hc]
  exact ⟨rfl,rfl,rfl⟩

section Readback
variable {V G I T J Z : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype G] [Nonempty G] [LinearOrder (V × G)] [Fintype I] [Fintype T]
  [Fintype Z] [DecidableEq Z]
  {H n : ℕ} (hH : a.packing ≤ H)
  (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
  (hdim : Fintype.card G = a.d) (hcount : Fintype.card I = a.L)
  (hw : totalLength W = a.W) (hv : Fintype.card V = n*H)
  (e : Experiment (V × G) Ω)
  (hg : e.γ = γ a.x) (hr : e.ρ = ρ a.x) (hτ : e.τ = a.τ)
  (laws : Activity.Principles ((V × G) ⊕ (V × G)))
  (labels : Ω → Word G → V → (Fin a.k → Bool) × J)
  (hd : ∀ w, 0 < e.P.mass w → Decodes W (labels w) (e.u w) (e.v w))
  (hp : ∀ w, 0 < e.P.mass w → ∀ t, 0 < μ.mass t → ∀ v, test t (reported W (labels w) v))
  (hs : ∀ w i j, e.u w i ≠ e.v w j → (a.Δ:ℝ) ≤ |(e.u w i : ℝ) - (e.v w j : ℝ)|)
  (map : ((V × G) → Bool) → Z) (hlen : Fintype.card Z ≤ 2^(n*a.hash H))
  {Hextra : ℝ}
  (hex : Hextra ≤ e.entropyF (fun w => (roots (labels w),map (e.X w))))

include hH hdim hcount hw hv hg hr hd hp hs hlen hex

/-- A direct contradiction to the negative promise, using the adjusted
score of the weak-signal entropy model. -/
theorem readback
    (h14 : n*((a.baseline H : ℝ) - a.gap H) ≤ (a.probe e hτ laws).adjusted Hextra) :
    ∃ p : Action V G, Readback.rejection W test μ p < (a.g:ℝ)/2 := by
  let q := a.probe e hτ laws
  have hk : Fintype.card (V → Fin a.k → Bool) ≤ 2^(Fintype.card V*a.k) := by
    rw [mul_comm (Fintype.card V),pow_mul]
    simp
  have hu : 3*e.uniformError (δ a.x) (β a.x) ≤ 1/2 := by
    rw [(a.exact_constants e hg hr).2.2]
    exact a.tiny.enlarged_small.le
  have hhash :
      (1-δ a.x+2*e.τ*QGapSignals.bitH q.t+2*e.τ)*Fintype.card (V × G) ≤
        (↑(n*a.hash H) : ℝ) := by
    rw [Fintype.card_prod,hv,hdim,hτ]
    push_cast
    exact a.hash_budget (a.hash_size hH) n
  have h14' : ((Fintype.card V*a.k : ℕ):ℝ) + ((n*a.hash H : ℕ):ℝ) -
      a.θ*(e.τ*QGapSignals.bitH q.t)*(q.β*e.γ^2)*Fintype.card (V × G) ≤ q.adjusted Hextra := by
    rw [Fintype.card_prod,hv,hdim,hτ,hg]
    push_cast
    apply le_trans _ h14
    simp only [baseline,gap,price,B,h,q,probe,Nat.cast_add,Nat.cast_mul]
    exact le_of_eq (by ring)
  have hhigh := q.high_pair e (fun w => roots (labels w)) map hk hlen
    (by rw [hr]; exact a.tiny.hrho.le) (by rw [hg]; exact a.tiny.hγ)
    (by rw [hg]; exact a.tiny.hsmall) (δ := δ a.x)
    (by rw [hg]; exact le_rfl) (show 0 < β a.x from pow_pos a.tiny.pos _)
    (by rw [hg]; exact a.tiny.hβ.2) a.θ_ok.2.le hhash hex h14'
  rw [Nat.cast_mul,Nat.cast_mul] at hhigh
  obtain ⟨p,hp'⟩ := e.readback W test μ a.k_pos labels hd hp hhigh hu
    (show (0:ℝ) < a.Δ by exact_mod_cast a.hΔ) hs
  obtain ⟨e1,e2,e3⟩ := a.exact_constants e hg hr
  have eβ : q.β = β a.x := rfl
  rw [eβ] at hp'
  refine ⟨p,hp'.trans_lt ?_⟩
  rw [hdim,hw,hcount,e1,e2,e3,hg,hr,hτ]
  exact a.rejection

/-- The false side of (14), for every n and every original input law. -/
theorem strict_score (hno : ∀ p : Action V G, (a.g:ℝ) ≤ Readback.rejection W test μ p) :
    (a.probe e hτ laws).adjusted Hextra < n*((a.baseline H:ℝ)-a.gap H) := by
  by_contra! h14
  obtain ⟨p,hp'⟩ := a.readback hH W test μ hdim hcount hw hv e hg hr hτ laws labels hd hp hs
    map hlen hex h14
  have hpos : (0:ℝ) < a.g := by exact_mod_cast a.hg
  linarith only [hpos,hno p,hp']

/-- The per-input upper bound (35), with the two physical estimates
displayed separately. The offsets b and b' are in bits per channel use. -/
theorem no_case {b b' : ℕ} {I f : ℝ} (hn : 0 < n)
    (hno : ∀ p : Action V G, (a.g:ℝ) ≤ Readback.rejection W test μ p)
    (hlin : f ≤ (a.probe e hτ laws).adjusted Hextra + n*((b:ℝ)+a.gap H/16))
    (h39 : I ≤ f+n*((b':ℝ)+a.gap H/16)) :
    I/n ≤ (a.offset H b b':ℝ) - 7*a.gap H/8 :=
  a.no_side hn (a.strict_score hH W test μ hdim hcount hw hv e hg hr hτ laws labels
    hd hp hs map hlen hex hno) hlin h39

end Readback

#print axioms readback
#print axioms strict_score
#print axioms no_case
end QGap.Small.Plan
