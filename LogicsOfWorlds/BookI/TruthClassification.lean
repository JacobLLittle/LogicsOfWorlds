import LogicsOfWorlds.BookI.TruthWorlds
import LogicsOfWorlds.BookVI.Atonic
import Mathlib.Order.Irreducible

/-!
# Which worlds admit a truth? The complete classification

`BookI/TruthWorlds.lean` showed that a point is treatable exactly when its non-maximal
affirmations have a **largest** element, which is then a coatom (`treatable_iff_coatom`);
that a world without coatoms, or with three coatoms, admits no truth; and that for worlds
that are coatomic and have enough points the answer is "some degree strictly between `µ`
and `M`, and at most two coatoms". Section 19.1 of the paper left open the worlds that are
not coatomic or lack points. This file answers the question for **every** frame.

## Points are prime degrees

A point of Book VI (p. 438) is a function `φ : T → {0, 1}` that conserves intersection and
envelope. Write `ΣE₀` for the envelope of the degrees it sends to `0` (p. 445). It is a
**prime degree**: it is not `M`, and an intersection `p ∩ q` lies below it only if `p` or `q`
does (Mathlib's `InfPrime`). Conversely every prime degree `z` gives the point "not below
`z`". So `pointEquivPrime : Point T ≃ {z // InfPrime z}`. Every coatom is prime
(`infPrime_of_isCoatom`).

## The classification

`admitsTruth_iff_pair`: a world admits a truth iff it has a coatom `s` and a prime degree
`z` with `s ≰ z` such that every degree other than `M` lies under `z` or under `s`.
Unfolding the two cases (`z` a coatom, or not) gives the final form,
`admitsTruth_iff`: a world admits a truth **iff**

* (A) `IsolatedTopOverPoint`: the degrees other than `M` have a greatest element `s` (the
  maximum is *isolated*), and some prime degree lies strictly below `s` (equivalently, the
  world of degrees under `s` has a point); or
* (B) `CoveredByTwoCoatoms`: there are two distinct coatoms `s`, `t` such that every
  degree other than `M` lies under `s` or under `t`.

## Consequences

* `not_admitsTruth_of_three`: three degrees other than `M`, any two of which join to `M`,
  forbid every truth. (Three coatoms are the special case.)
* `admitsTruth_prod_iff`: a product of two non-trivial worlds admits a truth iff both
  factors have an isolated maximum. `not_admitsTruth_pi`: three non-trivial factors of a
  product forbid every truth. In the language of the paper: with two independent scales a
  truth is possible when each scale has a last step before the maximum, with three it
  never is.
* `admitsTruth_newTop_iff`: a world with a **new maximum** added on top admits a truth iff
  the old world has a point.
* Both side conditions of `truth_iff_of_enoughPoints` are needed. `necessary_not_sufficient`
  and `atonic_two_two`: `2 × 2 × B`, with `B` an atomless complete Boolean algebra (the
  explicit one of `BookVI/Atonic.lean`), has a degree strictly between `µ` and `M` and only
  two coatoms, but no truth; it is not coatomic (`not_isCoatomic_two_two`). `atonic_newTop`:
  the atonic world with a new maximum is coatomic, has one coatom, and no truth; it does
  not have enough points (`not_enoughPoints_newTop_atonic`).
* `life_possible_iff_classification`: in a strict post-evental world, someone lives iff the
  transcendental satisfies (A) or (B).
-/

namespace LogicsOfWorlds

namespace BookI

open Appearing

variable {T : Type*} [Order.Frame T]

/-! ## Points are prime degrees -/

/-- A degree is **prime** (Mathlib: `InfPrime`) when it is not `M` and an intersection lies
below it only if one of the two degrees does. -/
theorem infPrime_iff {z : T} :
    InfPrime z ↔ z ≠ ⊤ ∧ ∀ p q : T, p ⊓ q ≤ z → p ≤ z ∨ q ≤ z :=
  ⟨fun h => ⟨fun hz => h.1 (isMax_iff_eq_top.2 hz), fun _ _ hpq => h.2 hpq⟩,
   fun h => ⟨fun hz => h.1 (isMax_iff_eq_top.1 hz), fun _ _ => h.2 _ _⟩⟩

/-- **A coatom is prime.** -/
theorem infPrime_of_isCoatom {s : T} (hs : IsCoatom s) : InfPrime s := by
  rw [infPrime_iff]
  refine ⟨hs.1, fun p q hpq => ?_⟩
  by_cases hp : p ≤ s
  · exact Or.inl hp
  by_cases hq : q ≤ s
  · exact Or.inr hq
  exfalso
  have hp' : s ⊔ p = ⊤ := hs.2 _ (lt_of_le_of_ne le_sup_left fun h => hp (h ▸ le_sup_right))
  have hq' : s ⊔ q = ⊤ := hs.2 _ (lt_of_le_of_ne le_sup_left fun h => hq (h ▸ le_sup_right))
  apply hs.1
  calc s = s ⊔ p ⊓ q := (sup_eq_left.2 hpq).symm
    _ = (s ⊔ p) ⊓ (s ⊔ q) := sup_inf_left s p q
    _ = ⊤ := by rw [hp', hq', inf_top_eq]

/-- The point of the world attached to a prime degree `z`: a degree is affirmed
iff it is not below `z`. -/
def pointOfPrime {z : T} (hz : InfPrime z) : BookVI.Point T where
  φ q := ¬ q ≤ z
  map_inf p q := by
    rw [infPrime_iff] at hz
    constructor
    · intro h
      exact ⟨fun hp => h (inf_le_left.trans hp), fun hq => h (inf_le_right.trans hq)⟩
    · rintro ⟨hp, hq⟩ h
      exact (hz.2 p q h).elim hp hq
  map_sSup B := by
    constructor
    · intro h
      by_contra hno
      exact h (sSup_le fun p hp => by
        by_contra hpz
        exact hno ⟨p, hp, hpz⟩)
    · rintro ⟨p, hp, hpz⟩ h
      exact hpz ((le_sSup hp).trans h)
  surj := ⟨⟨⊤, fun h => (infPrime_iff.1 hz).1 (top_le_iff.1 h)⟩, ⟨⊥, fun h => h bot_le⟩⟩

/-- The degree `ΣE₀` of a point (the envelope of what it sends to `0`) is prime. -/
theorem infPrime_zeroEnv (x : BookVI.Point T) : InfPrime x.zeroEnv := by
  rw [infPrime_iff]
  refine ⟨x.zeroEnv_ne_top, fun p q hpq => ?_⟩
  by_contra h
  rw [not_or] at h
  have hp : x.φ p := (x.φ_iff p).2 h.1
  have hq : x.φ q := (x.φ_iff q).2 h.2
  exact (x.φ_iff _).1 ((x.map_inf p q).2 ⟨hp, hq⟩) hpq

/-- **Points are prime degrees.** -/
def pointEquivPrime : BookVI.Point T ≃ {z : T // InfPrime z} where
  toFun x := ⟨x.zeroEnv, infPrime_zeroEnv x⟩
  invFun z := pointOfPrime z.property
  left_inv x := by
    ext q
    exact (x.φ_iff q).symm
  right_inv z := by
    apply Subtype.ext
    change sSup {p : T | ¬ ¬ p ≤ z.val} = z.val
    exact le_antisymm (sSup_le fun p hp => not_not.1 hp) (le_sSup (fun h => h le_rfl))

/-! ## The classification -/

/-- A world **admits a truth** when some point of the world is treatable (`Treatable`):
by `treats_iff_of_strict` this is the possibility, in a strict world, that a body treats a
point (Book I, the fifth condition of p. 490). -/
def AdmitsTruth (T : Type*) [Order.Frame T] : Prop :=
  ∃ x : BookVI.Point T, Treatable x.toPointLike

/-- **A truth is a prime degree together with a coatom.** A world admits a truth iff there
are a coatom `s` and a prime degree `z`, with `s` not below `z`, such that every degree other
than `M` lies under `z` or under `s`. The point is "not below `z`", and `s` is the
supremum of its non-maximal affirmations. -/
theorem admitsTruth_iff_pair :
    AdmitsTruth T ↔ ∃ s z : T, IsCoatom s ∧ InfPrime z ∧ ¬ s ≤ z ∧
      ∀ q : T, q ≠ ⊤ → q ≤ z ∨ q ≤ s := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs, hφs, hle⟩ := (treatable_iff_coatom x).1 hx
    refine ⟨s, x.zeroEnv, hs, infPrime_zeroEnv x, fun h => ?_, fun q hq => ?_⟩
    · exact x.not_zeroEnv (x.mono h hφs)
    · by_cases hφq : x.φ q
      · exact Or.inr (hle q hφq hq)
      · exact Or.inl (le_sSup hφq)
  · rintro ⟨s, z, hs, hz, hsz, hcov⟩
    refine ⟨pointOfPrime hz, (treatable_iff_coatom _).2 ⟨s, hs, hsz, fun p hp hpt => ?_⟩⟩
    exact (hcov p hpt).resolve_left hp

/-- (A) **An isolated maximum over a point**: the degrees other than `M` have a greatest
element `s`, and some prime degree lies strictly below `s` (equivalently, the world of the
degrees under `s` has a point). -/
def IsolatedTopOverPoint (T : Type*) [Order.Frame T] : Prop :=
  ∃ s : T, IsGreatest {q : T | q ≠ ⊤} s ∧ ∃ z : T, z < s ∧ InfPrime z

/-- (B) **Two coatoms that cover**: two distinct coatoms such that every degree other than
`M` lies under one of them. -/
def CoveredByTwoCoatoms (T : Type*) [Order.Frame T] : Prop :=
  ∃ s t : T, IsCoatom s ∧ IsCoatom t ∧ s ≠ t ∧ ∀ q : T, q ≠ ⊤ → q ≤ s ∨ q ≤ t

/-- **The classification of worlds that admit a truth.** A world admits a truth iff either
its maximum is isolated over a world with a point (A), or two coatoms cover everything below
the maximum (B). No hypothesis on the world: no coatomicity, no enough points. -/
theorem admitsTruth_iff :
    AdmitsTruth T ↔ IsolatedTopOverPoint T ∨ CoveredByTwoCoatoms T := by
  rw [admitsTruth_iff_pair]
  constructor
  · rintro ⟨s, z, hs, hz, hsz, hcov⟩
    by_cases hzc : IsCoatom z
    · exact Or.inr ⟨s, z, hs, hzc, fun h => hsz h.le, fun q hq => (hcov q hq).symm⟩
    · left
      have hz0 : z ≠ ⊤ := (infPrime_iff.1 hz).1
      obtain ⟨q, hzq, hq⟩ : ∃ q, z < q ∧ q ≠ ⊤ := by
        by_contra hno
        exact hzc ⟨hz0, fun b hb => by_contra fun hbt => hno ⟨b, hb, hbt⟩⟩
      have hzs : z < s := by
        rcases hcov q hq with h | h
        · exact absurd h hzq.not_ge
        · exact hzq.trans_le h
      refine ⟨s, ⟨hs.1, fun r hr => ?_⟩, z, hzs, hz⟩
      rcases hcov r hr with h | h
      · exact h.trans hzs.le
      · exact h
  · rintro (⟨s, ⟨hs0, hsub⟩, z, hzs, hz⟩ | ⟨s, t, hs, ht, hst, hcov⟩)
    · refine ⟨s, z, ⟨hs0, fun b hb => ?_⟩, hz, hzs.not_ge, fun q hq => Or.inr (hsub hq)⟩
      by_contra hbt
      exact hb.not_ge (hsub hbt)
    · exact ⟨s, t, hs, infPrime_of_isCoatom ht, coatom_not_le hs ht hst,
        fun q hq => (hcov q hq).symm⟩

/-! ## Obstructions -/

/-- **Three non-maximal degrees, any two of which join to `M`, forbid every truth.** -/
theorem not_admitsTruth_of_three {x y z : T} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤)
    (hxy : x ⊔ y = ⊤) (hxz : x ⊔ z = ⊤) (hyz : y ⊔ z = ⊤) : ¬ AdmitsTruth T := by
  rw [admitsTruth_iff]
  rintro (⟨s, ⟨hs0, hsub⟩, -⟩ | ⟨s, t, hs, ht, -, hcov⟩)
  · exact hs0 (top_le_iff.1 (hxy ▸ sup_le (hsub hx) (hsub hy)))
  · have key : ∀ {a b c : T}, IsCoatom c → a ≤ c → b ≤ c → a ⊔ b ≠ ⊤ :=
      fun hc ha hb h => hc.1 (top_le_iff.1 (h ▸ sup_le ha hb))
    rcases hcov x hx with h1 | h1 <;> rcases hcov y hy with h2 | h2 <;>
      rcases hcov z hz with h3 | h3 <;>
      first
      | exact key hs h1 h2 hxy | exact key hs h1 h3 hxz | exact key hs h2 h3 hyz
      | exact key ht h1 h2 hxy | exact key ht h1 h3 hxz | exact key ht h2 h3 hyz

/-! ## Products of worlds -/

section Products

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- A world has an **isolated maximum** when the degrees other than `M` have a greatest
element. -/
def HasIsolatedTop (L : Type*) [Order.Frame L] : Prop :=
  ∃ c : L, IsGreatest {q : L | q ≠ ⊤} c

/-- A product of two non-trivial worlds never has an isolated maximum: `(M, µ)` and
`(µ, M)` are both below `(M, M)` and join to it. -/
theorem not_hasIsolatedTop_prod [Nontrivial L] [Nontrivial M] : ¬ HasIsolatedTop (L × M) := by
  rintro ⟨s, hs0, hsub⟩
  have h1 : ((⊤ : L), (⊥ : M)) ≤ s := hsub fun h => bot_ne_top (congrArg Prod.snd h)
  have h2 : ((⊥ : L), (⊤ : M)) ≤ s := hsub fun h => bot_ne_top (congrArg Prod.fst h)
  exact hs0 (Prod.ext (top_le_iff.1 h1.1) (top_le_iff.1 h2.2))

/-- If `s = (M, s₂)` and `t = (t₁, M)` cover every degree other than `(M, M)`, then `t₁` and
`s₂` are the greatest degrees other than `M` of the two factors. -/
theorem isolated_of_cover {s t : L × M} (hs1 : s.1 = ⊤) (ht2 : t.2 = ⊤) (hs : s ≠ ⊤)
    (ht : t ≠ ⊤) (hcov : ∀ q : L × M, q ≠ ⊤ → q ≤ s ∨ q ≤ t) :
    HasIsolatedTop L ∧ HasIsolatedTop M := by
  have hs2 : s.2 ≠ ⊤ := fun h => hs (Prod.ext hs1 h)
  have ht1 : t.1 ≠ ⊤ := fun h => ht (Prod.ext h ht2)
  refine ⟨⟨t.1, ht1, fun a ha => ?_⟩, ⟨s.2, hs2, fun b hb => ?_⟩⟩
  · have hne : ((a, ⊤) : L × M) ≠ ⊤ := fun h => ha (congrArg Prod.fst h)
    rcases hcov _ hne with h | h
    · exact absurd (top_le_iff.1 h.2) hs2
    · exact h.1
  · have hne : ((⊤, b) : L × M) ≠ ⊤ := fun h => hb (congrArg Prod.snd h)
    rcases hcov _ hne with h | h
    · exact h.2
    · exact absurd (top_le_iff.1 h.1) ht1

/-- **A product of two non-trivial worlds admits a truth iff both have an isolated maximum.**
If the maxima are isolated, with greatest other degrees `c` and `d`, the coatoms
`(c, M)` and `(M, d)` cover everything below `(M, M)`. Conversely the first case of the
classification is impossible in a product, and in the second the two coatoms must lie in
different factors, which forces both maxima to be isolated. -/
theorem admitsTruth_prod_iff [Nontrivial L] [Nontrivial M] :
    AdmitsTruth (L × M) ↔ HasIsolatedTop L ∧ HasIsolatedTop M := by
  rw [admitsTruth_iff]
  constructor
  · rintro (⟨s, hs, -⟩ | ⟨s, t, hs, ht, -, hcov⟩)
    · exact absurd ⟨s, hs⟩ not_hasIsolatedTop_prod
    · have hu1 : ((⊤ : L), (⊥ : M)) ≠ ⊤ := fun h => bot_ne_top (congrArg Prod.snd h)
      have hu2 : ((⊥ : L), (⊤ : M)) ≠ ⊤ := fun h => bot_ne_top (congrArg Prod.fst h)
      have key : ∀ c : L × M, IsCoatom c → ((⊤ : L), (⊥ : M)) ≤ c → ((⊥ : L), (⊤ : M)) ≤ c →
          False := fun c hc h1 h2 =>
        hc.1 (Prod.ext (top_le_iff.1 h1.1) (top_le_iff.1 h2.2))
      rcases hcov _ hu1 with h1 | h1 <;> rcases hcov _ hu2 with h2 | h2
      · exact (key s hs h1 h2).elim
      · exact isolated_of_cover (top_le_iff.1 h1.1) (top_le_iff.1 h2.2) hs.1 ht.1 hcov
      · exact isolated_of_cover (s := t) (t := s) (top_le_iff.1 h1.1) (top_le_iff.1 h2.2)
          ht.1 hs.1 fun q hq => (hcov q hq).symm
      · exact (key t ht h1 h2).elim
  · rintro ⟨⟨c, hc0, hc⟩, ⟨d, hd0, hd⟩⟩
    refine Or.inr ⟨(c, ⊤), (⊤, d), ⟨fun h => hc0 (congrArg Prod.fst h), fun b hb => ?_⟩,
      ⟨fun h => hd0 (congrArg Prod.snd h), fun b hb => ?_⟩, fun h => hc0 (congrArg Prod.fst h),
      fun q hq => ?_⟩
    · refine Prod.ext (by_contra fun h => hb.not_ge ⟨hc h, le_top⟩) (top_le_iff.1 hb.le.2)
    · refine Prod.ext (top_le_iff.1 hb.le.1) (by_contra fun h => hb.not_ge ⟨le_top, hd h⟩)
    · by_cases ha : q.1 = ⊤
      · have hb : q.2 ≠ ⊤ := fun h => hq (Prod.ext ha h)
        exact Or.inr ⟨le_top, hd hb⟩
      · exact Or.inl ⟨hc ha, le_top⟩

end Products

/-! ## A new maximum on top -/

/-- Adding a new maximum to a frame keeps it a frame (distributivity of `WithTop`). -/
theorem withTop_inf_sSup_le {L : Type*} [Order.Frame L] (a : WithTop L) (s : Set (WithTop L)) :
    a ⊓ sSup s ≤ ⨆ b ∈ s, a ⊓ b := by
  induction a using WithTop.recTopCoe with
  | top =>
    rw [top_inf_eq]
    exact sSup_le fun b hb => le_iSup₂_of_le b hb (by rw [top_inf_eq])
  | coe a =>
    by_cases h : (⊤ : WithTop L) ∈ s
    · calc (a : WithTop L) ⊓ sSup s ≤ ↑a := inf_le_left
        _ = ↑a ⊓ ⊤ := (inf_top_eq _).symm
        _ ≤ ⨆ b ∈ s, ↑a ⊓ b := le_iSup₂_of_le ⊤ h le_rfl
    · have hs : sSup s = ↑(sSup ((↑) ⁻¹' s : Set L)) := WithTop.sSup_eq h (OrderTop.bddAbove _)
      rw [hs, ← WithTop.coe_inf, inf_sSup_eq, ← sSup_image,
        WithTop.coe_sSup' (OrderTop.bddAbove _)]
      refine sSup_le ?_
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact le_iSup₂_of_le (↑b) hb (WithTop.coe_inf a b).le

/-- The world `L` with a **new maximum** added on top: a degree is the new maximum or an old
degree. (A type synonym for `WithTop L`, so that the frame structure below does not clash
with other instances.) -/
def NewTop (L : Type*) : Type _ := WithTop L

namespace NewTop

variable {L : Type*} [Order.Frame L]

/-- An old degree, seen in the enlarged world. -/
def of (a : L) : NewTop L := (a : WithTop L)

noncomputable instance : CompleteLattice (NewTop L) :=
  inferInstanceAs (CompleteLattice (WithTop L))

noncomputable instance : Order.Frame (NewTop L) :=
  Order.Frame.ofMinimalAxioms ⟨fun a s => withTop_inf_sSup_le a s⟩

/-- Case analysis: a degree of the enlarged world is the new maximum or an old degree. -/
@[elab_as_elim]
protected def recTopOf {motive : NewTop L → Sort*} (top : motive ⊤) (of : ∀ a : L, motive (of a)) :
    ∀ q, motive q :=
  WithTop.recTopCoe top of

theorem of_le_of {a b : L} : of a ≤ of b ↔ a ≤ b := WithTop.coe_le_coe

theorem of_lt_of {a b : L} : of a < of b ↔ a < b := WithTop.coe_lt_coe

theorem of_ne_top (a : L) : of a ≠ ⊤ := WithTop.coe_ne_top

theorem of_lt_top (a : L) : of a < ⊤ := WithTop.coe_lt_top a

theorem of_inf (a b : L) : of (a ⊓ b) = of a ⊓ of b := WithTop.coe_inf a b

end NewTop

namespace NewTop

variable {L : Type*} [Order.Frame L]

/-- The degrees other than the new maximum have the old maximum as their greatest element. -/
theorem isGreatest_of_top : IsGreatest {q : NewTop L | q ≠ ⊤} (of ⊤) :=
  ⟨of_ne_top _, fun q hq => by
    induction q using NewTop.recTopOf with
    | top => exact (hq rfl).elim
    | of a => exact of_le_of.2 le_top⟩

/-- The old maximum is the only coatom of the enlarged world. -/
theorem eq_of_top_of_isCoatom {c : NewTop L} (hc : IsCoatom c) : c = of ⊤ := by
  induction c using NewTop.recTopOf with
  | top => exact (hc.1 rfl).elim
  | of a =>
    by_contra h
    have ha : a ≠ ⊤ := fun h' => h (h' ▸ rfl)
    exact of_ne_top (⊤ : L) (hc.2 (of ⊤) (of_lt_of.2 (lt_top_iff_ne_top.2 ha)))

/-- Below the old maximum, the prime degrees of the enlarged world are the old prime degrees. -/
theorem infPrime_of_iff {a : L} (ha : a ≠ ⊤) : InfPrime (of a) ↔ InfPrime a := by
  rw [infPrime_iff, infPrime_iff]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨ha, fun p q hpq => ?_⟩
    have := h (of p) (of q) (by rw [← of_inf]; exact of_le_of.2 hpq)
    exact this.imp of_le_of.1 of_le_of.1
  · rintro ⟨-, h⟩
    refine ⟨of_ne_top a, fun p q hpq => ?_⟩
    induction p using NewTop.recTopOf with
    | top => exact Or.inr (by rwa [top_inf_eq] at hpq)
    | of p =>
      induction q using NewTop.recTopOf with
      | top => exact Or.inl (by rwa [inf_top_eq] at hpq)
      | of q =>
        rw [← of_inf, of_le_of] at hpq
        exact (h p q hpq).imp of_le_of.2 of_le_of.2

end NewTop

/-- **A world with a new maximum on top admits a truth iff the old world has a point.** -/
theorem admitsTruth_newTop_iff {L : Type*} [Order.Frame L] :
    AdmitsTruth (NewTop L) ↔ Nonempty (BookVI.Point L) := by
  rw [admitsTruth_iff]
  constructor
  · rintro (⟨s, hs, z, hzs, hz⟩ | ⟨s, t, hs, ht, hst, -⟩)
    · obtain rfl : s = NewTop.of ⊤ := hs.unique NewTop.isGreatest_of_top
      induction z using NewTop.recTopOf with
      | top => exact absurd hzs (not_lt_of_ge le_top)
      | of a =>
        have ha : a ≠ ⊤ := fun h => (NewTop.of_lt_of.1 hzs).ne h
        exact ⟨pointOfPrime ((NewTop.infPrime_of_iff ha).1 hz)⟩
    · exact absurd ((NewTop.eq_of_top_of_isCoatom hs).trans
        (NewTop.eq_of_top_of_isCoatom ht).symm) hst
  · rintro ⟨x⟩
    exact Or.inl ⟨NewTop.of ⊤, NewTop.isGreatest_of_top, NewTop.of x.zeroEnv,
      NewTop.of_lt_of.2 (lt_top_iff_ne_top.2 x.zeroEnv_ne_top),
      (NewTop.infPrime_of_iff x.zeroEnv_ne_top).2 (infPrime_zeroEnv x)⟩

/-- **The atonic world with a new maximum admits no truth**, although it has a coatom under
which everything else lies. -/
theorem not_admitsTruth_newTop_atonic : ¬ AdmitsTruth (NewTop BookVI.Tree.World) := by
  rw [admitsTruth_newTop_iff]
  exact not_nonempty_iff.2 BookVI.Tree.atonic

namespace NewTop

variable {L : Type*} [Order.Frame L]

theorem isCoatom_of_top : IsCoatom (of ⊤ : NewTop L) :=
  ⟨of_ne_top _, fun _ hb => by_contra fun h => hb.not_ge (isGreatest_of_top.2 h)⟩

/-- The enlarged world is coatomic: everything other than the new maximum lies under the old
one. -/
theorem isCoatomic : IsCoatomic (NewTop L) :=
  ⟨fun b => by
    by_cases hb : b = ⊤
    · exact Or.inl hb
    · exact Or.inr ⟨of ⊤, isCoatom_of_top, isGreatest_of_top.2 hb⟩⟩

omit [Order.Frame L] in
theorem of_injective : Function.Injective (of : L → NewTop L) := WithTop.coe_injective

theorem of_bot : of (⊥ : L) = ⊥ := rfl

end NewTop

/-- In the atonic world with a new maximum, the only prime degree is the old maximum. -/
theorem newTop_atonic_prime (z : NewTop BookVI.Tree.World) (hz : InfPrime z) :
    z = NewTop.of ⊤ := by
  induction z using NewTop.recTopOf with
  | top => exact ((infPrime_iff.1 hz).1 rfl).elim
  | of a =>
    by_cases ha : a = ⊤
    · rw [ha]
    · exact (BookVI.Tree.atonic.false (pointOfPrime ((NewTop.infPrime_of_iff ha).1 hz))).elim

/-- **The points of the atonic world with a new maximum do not separate its degrees**: the only
point affirms nothing but `M`. So the second side condition of `truth_iff_of_enoughPoints`
cannot be dropped either. -/
theorem not_enoughPoints_newTop_atonic : ¬ BookVI.EnoughPoints (NewTop BookVI.Tree.World) := by
  intro h
  have hle : ¬ NewTop.of (⊤ : BookVI.Tree.World) ≤ NewTop.of ⊥ := fun h' =>
    BookVI.Tree.nontrivial (le_bot_iff.1 (NewTop.of_le_of.1 h'))
  obtain ⟨x, hx, -⟩ := BookVI.enoughPoints_iff.1 h _ _ hle
  have hz := newTop_atonic_prime _ (infPrime_zeroEnv x)
  exact ((x.φ_iff _).1 hx) (hz ▸ le_rfl)

/-- **The atonic world with a new maximum**: one coatom, a degree strictly between `µ` and
`M`, coatomic, but its points do not separate the degrees, and it admits no truth. -/
theorem atonic_newTop :
    ((∃ p : NewTop BookVI.Tree.World, p ≠ ⊥ ∧ p ≠ ⊤) ∧
        AtMostTwoCoatoms (NewTop BookVI.Tree.World)) ∧
      IsCoatomic (NewTop BookVI.Tree.World) ∧ ¬ BookVI.EnoughPoints (NewTop BookVI.Tree.World) ∧
      ¬ AdmitsTruth (NewTop BookVI.Tree.World) := by
  refine ⟨⟨⟨NewTop.of ⊤, fun h => ?_, NewTop.of_ne_top _⟩, fun a b c ha hb _ =>
    Or.inl ((NewTop.eq_of_top_of_isCoatom ha).trans (NewTop.eq_of_top_of_isCoatom hb).symm)⟩,
    NewTop.isCoatomic, not_enoughPoints_newTop_atonic, not_admitsTruth_newTop_atonic⟩
  exact BookVI.Tree.nontrivial (NewTop.of_injective (h.trans NewTop.of_bot.symm))

/-! ## Three scales forbid every truth -/

section Scales

variable {ι : Type*} {F : ι → Type*} [∀ i, Order.Frame (F i)]

/-- **Three independent scales forbid every truth.** If a world is a product of frames and
three of its factors are non-trivial, it admits no truth (whatever the other factors are). -/
theorem not_admitsTruth_pi {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (⊥ : F i) ≠ ⊤) (hj : (⊥ : F j) ≠ ⊤) (hk : (⊥ : F k) ≠ ⊤) :
    ¬ AdmitsTruth (∀ i, F i) := by
  classical
  have hne : ∀ m : ι, (⊥ : F m) ≠ ⊤ → Function.update (⊤ : ∀ i, F i) m ⊥ ≠ ⊤ := by
    intro m hm h
    apply hm
    simpa using congrFun h m
  have hjoin : ∀ a b : ι, a ≠ b →
      Function.update (⊤ : ∀ i, F i) a ⊥ ⊔ Function.update (⊤ : ∀ i, F i) b ⊥ = ⊤ := by
    intro a b hab
    funext m
    by_cases hma : m = a
    · subst hma
      simp [Function.update_of_ne hab]
    · by_cases hmb : m = b
      · subst hmb
        simp [Function.update_of_ne hma]
      · simp [Function.update_of_ne hma, Function.update_of_ne hmb]
  exact not_admitsTruth_of_three (hne i hi) (hne j hj) (hne k hk) (hjoin i j hij)
    (hjoin i k hik) (hjoin j k hjk)

end Scales

/-! ## `2 × 2 × B`: the criterion by coatoms is not enough -/

section TwoTwoB

/-- The coatoms of a product. -/
theorem isCoatom_prod_iff {L M : Type*} [PartialOrder L] [PartialOrder M] [BoundedOrder L]
    [BoundedOrder M] {a : L} {b : M} :
    IsCoatom (a, b) ↔ (IsCoatom a ∧ b = ⊤) ∨ (a = ⊤ ∧ IsCoatom b) := by
  rw [← covBy_top_iff, ← covBy_top_iff, ← covBy_top_iff]
  exact Prod.mk_covBy_mk_iff.trans (or_congr Iff.rfl and_comm)

theorem isCoatom_bool_iff {c : Bool} : IsCoatom c ↔ c = false := by
  cases c
  · exact ⟨fun _ => rfl, fun _ => ⟨by decide, fun b hb => by cases b <;> simp_all⟩⟩
  · exact ⟨fun h => (h.1 rfl).elim, fun h => by simp at h⟩

variable {B : Type*} [Order.Frame B]

/-- **`2 × 2 × B` admits no truth** whenever `B` is a non-trivial world: it has three
non-trivial scales. -/
theorem not_admitsTruth_two_two (hB : (⊥ : B) ≠ ⊤) : ¬ AdmitsTruth ((Bool × Bool) × B) := by
  refine not_admitsTruth_of_three (x := ((true, false), ⊤)) (y := ((false, true), ⊤))
    (z := ((true, true), ⊥)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    simp [Prod.ext_iff] at h
  · intro h
    simp [Prod.ext_iff] at h
  · intro h
    exact hB (by simpa [Prod.ext_iff] using congrArg Prod.snd h)
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]

/-- When `B` has no coatom, the coatoms of `2 × 2 × B` are `(1, 0, M)` and `(0, 1, M)`. -/
theorem isCoatom_two_two (hB : ∀ b : B, ¬ IsCoatom b) (c : (Bool × Bool) × B) (hc : IsCoatom c) :
    c = ((true, false), ⊤) ∨ c = ((false, true), ⊤) := by
  obtain ⟨⟨c₁, c₂⟩, b⟩ := c
  rw [isCoatom_prod_iff] at hc
  rcases hc with ⟨hc, rfl⟩ | ⟨-, hb⟩
  · rw [isCoatom_prod_iff] at hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [isCoatom_bool_iff] at h1
      have h2' : c₂ = true := h2
      subst h1 h2'
      exact Or.inr rfl
    · rw [isCoatom_bool_iff] at h2
      have h1' : c₁ = true := h1
      subst h2 h1'
      exact Or.inl rfl
  · exact (hB b hb).elim

/-- When `B` has no coatom, `2 × 2 × B` has only two coatoms. -/
theorem atMostTwoCoatoms_two_two (hB : ∀ b : B, ¬ IsCoatom b) :
    AtMostTwoCoatoms ((Bool × Bool) × B) := by
  intro a b c ha hb hc
  rcases isCoatom_two_two hB a ha with rfl | rfl <;>
    rcases isCoatom_two_two hB b hb with rfl | rfl <;>
    rcases isCoatom_two_two hB c hc with rfl | rfl <;> simp

/-- `2 × 2 × B` is **not coatomic** when `B` is non-trivial and has no coatom: the degree
`(1, 1, µ)` lies under no coatom. -/
theorem not_isCoatomic_two_two (hB0 : (⊥ : B) ≠ ⊤) (hB : ∀ b : B, ¬ IsCoatom b) :
    ¬ IsCoatomic ((Bool × Bool) × B) := by
  intro h
  rcases h.eq_top_or_exists_le_coatom (((true, true), ⊥) : (Bool × Bool) × B) with h1 | ⟨c, hc, hle⟩
  · exact hB0 (by simpa [Prod.ext_iff] using congrArg Prod.snd h1)
  · rcases isCoatom_two_two hB c hc with rfl | rfl
    · exact absurd (show (true : Bool) ≤ false from hle.1.2) (by decide)
    · exact absurd (show (true : Bool) ≤ false from hle.1.1) (by decide)

/-- **The old criterion is necessary but not sufficient.** For an atomless `B` the world
`2 × 2 × B` has a degree strictly between `µ` and `M` and only two coatoms, yet it admits
no truth. It is not coatomic, so the first side condition of `truth_iff_of_enoughPoints`
cannot be dropped. -/
theorem necessary_not_sufficient (hB0 : (⊥ : B) ≠ ⊤) (hB : ∀ b : B, ¬ IsCoatom b) :
    ((∃ p : (Bool × Bool) × B, p ≠ ⊥ ∧ p ≠ ⊤) ∧ AtMostTwoCoatoms ((Bool × Bool) × B)) ∧
      ¬ IsCoatomic ((Bool × Bool) × B) ∧ ¬ AdmitsTruth ((Bool × Bool) × B) := by
  refine ⟨⟨⟨((true, false), ⊤), ?_, ?_⟩, atMostTwoCoatoms_two_two hB⟩,
    not_isCoatomic_two_two hB0 hB, not_admitsTruth_two_two hB0⟩
  · intro h
    simp [Prod.ext_iff] at h
  · intro h
    simp [Prod.ext_iff] at h

end TwoTwoB

/-- **With `B` the atonic world, `2 × 2 × B` has two coatoms and no truth.** -/
theorem atonic_two_two :
    ((∃ p : (Bool × Bool) × BookVI.Tree.World, p ≠ ⊥ ∧ p ≠ ⊤) ∧
        AtMostTwoCoatoms ((Bool × Bool) × BookVI.Tree.World)) ∧
      ¬ IsCoatomic ((Bool × Bool) × BookVI.Tree.World) ∧
      ¬ AdmitsTruth ((Bool × Bool) × BookVI.Tree.World) :=
  necessary_not_sufficient BookVI.Tree.nontrivial.symm
    fun b hb => BookVI.Tree.no_isolate bᶜ (isAtom_compl.2 hb)

/-! ## Life -/

section Life

variable {A : Type*} {W : Appearing T A} {ε : A}

/-- **Life is possible in a strict post-evental world iff its transcendental has a last step
below `M` over a point, or two coatoms that cover everything short of `M`.** -/
theorem life_possible_iff_classification (hS : W.StrictMaterialist) (hε : W.E ε = ⊤) :
    (∃ y, Lives W ε y) ↔ IsolatedTopOverPoint T ∨ CoveredByTwoCoatoms T :=
  (life_possible_iff hS hε).trans admitsTruth_iff

end Life

/-! ## Checks: worlds we already knew -/

section Checks

theorem hasIsolatedTop_bool : HasIsolatedTop Bool :=
  ⟨false, by decide, fun q hq => by
    cases q with
    | false => exact le_rfl
    | true => exact (hq rfl).elim⟩

theorem hasIsolatedTop_fin3 : HasIsolatedTop (Fin 3) :=
  ⟨1, by decide, fun q hq => by
    fin_cases q
    · decide
    · exact le_rfl
    · exact (hq rfl).elim⟩

/-- **The four-element algebra admits a truth** (Finding 34), as the product of two Twos. -/
theorem admitsTruth_bool_prod : AdmitsTruth (Bool × Bool) :=
  admitsTruth_prod_iff.2 ⟨hasIsolatedTop_bool, hasIsolatedTop_bool⟩

/-- **The grid `Fin 3 × Fin 3` admits a truth** (`Grid.treatable`), now as a corollary. -/
theorem admitsTruth_grid : AdmitsTruth (Fin 3 × Fin 3) :=
  admitsTruth_prod_iff.2 ⟨hasIsolatedTop_fin3, hasIsolatedTop_fin3⟩

/-- **The cube `Bool × Bool × Bool` admits none** (`Powerset3.not_treatable`), now as a
corollary of the three-scales theorem. -/
theorem not_admitsTruth_cube : ¬ AdmitsTruth ((Bool × Bool) × Bool) :=
  not_admitsTruth_two_two (by decide)

end Checks

end BookI

end LogicsOfWorlds
