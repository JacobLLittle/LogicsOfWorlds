import LogicsOfWorlds.BookI.Conditions
import LogicsOfWorlds.BookVI.Spatial
import Mathlib.Order.Atoms.Finite
import Mathlib.Topology.Sets.Opens

/-!
# Which worlds admit a truth?

Badiou ends his analysis of the four conditions on a body with the claim
that "some truths are therefore always possible" (p. 491), and the
Conclusion makes life depend on it: "To live is thus an incorporation into
the present under the faithful form of a subject" (p. 508).
`BookI/Conditions.lean` showed that under the strict postulate the question
"can a point be treated?" depends only on the transcendental `T` and the
point (`treats_iff_of_strict`), that a point can be treated exactly when it
is *treatable* (`Treatable`), and that the answer is "almost never" for
Boolean algebras (`boolean_treatable_iff`: only the four-element algebra)
and for chains (`linear_treatable_iff`: only when `M` is isolated from
below). This file answers the question for arbitrary transcendentals.

## The general criterion

`treatable_iff_coatom`: a Book VI point is treatable exactly when the
non-maximal degrees that affirm it have a **largest** element `s`; that
element is then a **coatom** of `T` (nothing lies strictly between `s` and
`M`). So a truth needs a degree that sits immediately below the maximum, and
the point must stay below it.

## What this forbids

* `not_treatable_of_no_coatom`: a world without coatoms admits no truth.
  This is the chain case `ℕ ∪ {∞}` again, and also every atomless Boolean
  algebra, every dense order, and so on.
* `not_treatable_of_three_coatoms`: **a world with three coatoms admits no
  truth.** Two distinct coatoms join to `M`, so the coatom `s` of a treatable
  point is the join of its meets with them; a point respects joins, so it
  affirms one of those meets and hence one of the coatoms; and an affirmed
  coatom can only be `s`. With three coatoms two of them would have to be
  `s`.

So the region just below `M` must be at most a Two: one degree under the
maximum, or exactly two degrees whose union is the maximum.

## What this permits

* `treatable_of_isolated`: if `M` is isolated from below (the non-maximal
  degrees have a supremum below `M`), every point that affirms some
  non-maximal degree is treatable.
* `treatable_of_two_coatoms`: if two coatoms `s`, `t` cover everything below
  `M`, a point that affirms `s` and denies `t` is treatable.

## Exact answers

* `truth_iff_of_enoughPoints`: in a world where every degree below `M` lies
  under a coatom and the points separate degrees (Book VI's "enough
  points"), a truth is possible **iff the world has a degree strictly between
  `µ` and `M` and at most two coatoms**. Every finite world qualifies
  (`enoughPoints_of_wellFoundedLT`), so `finite_truth_iff` decides the
  question for all finite transcendentals, and `finite_life_possible_iff`
  says when anyone can live in a finite strict world.
* `t1_truth_iff`: if the transcendental is the topology of a `T₁` space
  (every metric space, every Hausdorff space), a truth is possible **iff the
  space has exactly two points**. The real line, the plane, Cantor space:
  none of these worlds admits a truth, although each of their places is a
  point of the world (`placePoint`).
* `Grid.treatable`: the grid `Fin 3 × Fin 3`, two independent three-step
  scales, is neither Boolean nor linear and its maximum is not isolated
  (it is the union of the two coatoms), yet it admits a truth.
-/

namespace LogicsOfWorlds

namespace BookI

open Appearing

variable {T : Type*} [Order.Frame T]

/-! ## Coatoms -/

/-- Two distinct coatoms join to `M`. -/
theorem coatom_sup_eq_top {a b : T} (ha : IsCoatom a) (hb : IsCoatom b) (hab : a ≠ b) :
    a ⊔ b = ⊤ := by
  rcases (le_sup_left : a ≤ a ⊔ b).lt_or_eq with h | h
  · exact ha.2 _ h
  · have hba : b ≤ a := le_sup_right.trans h.ge
    rcases hba.lt_or_eq with h' | h'
    · exact absurd (hb.2 a h') ha.1
    · exact absurd h'.symm hab

/-- Distinct coatoms are incomparable. -/
theorem coatom_not_le {a b : T} (ha : IsCoatom a) (hb : IsCoatom b) (hab : a ≠ b) :
    ¬ a ≤ b := fun h => by
  rcases h.lt_or_eq with hlt | heq
  · exact hb.1 (ha.2 b hlt)
  · exact hab heq

/-! ## The general criterion -/

/-- **A point is treatable iff its non-maximal affirmations have a largest
element, which is then a coatom.** The forward direction takes `s` to be the
supremum of the non-maximal affirmations (`affSup`): a point respects
envelopes, so it affirms `s`; and anything strictly above `s` is affirmed,
so it is `M`. -/
theorem treatable_iff_coatom (x : BookVI.Point T) :
    Treatable x.toPointLike ↔ ∃ s, IsCoatom s ∧ x.φ s ∧ ∀ p, x.φ p → p ≠ ⊤ → p ≤ s := by
  constructor
  · rintro ⟨⟨p₀, hp₀, hφ₀⟩, hs⟩
    have hφs : x.φ (affSup x.toPointLike) := by
      unfold affSup
      exact (x.map_sSup _).2 ⟨p₀, ⟨hp₀, hφ₀⟩, hφ₀⟩
    have hle : ∀ p, x.φ p → p ≠ ⊤ → p ≤ affSup x.toPointLike := fun p hp hpt =>
      le_sSup ⟨hpt, hp⟩
    refine ⟨affSup x.toPointLike, ⟨hs, fun b hb => ?_⟩, hφs, hle⟩
    by_cases hbt : b = ⊤
    · exact hbt
    · exact absurd (hle b (x.mono hb.le hφs) hbt) hb.not_ge
  · rintro ⟨s, hs, hφs, hle⟩
    refine ⟨⟨s, hs.1, hφs⟩, fun h => hs.1 (top_le_iff.1 (h.symm.le.trans ?_))⟩
    exact sSup_le fun p hp => hle p hp.2 hp.1

/-- An affirmed coatom of a treatable point is its coatom `s`. -/
theorem coatom_eq_of_affirmed {x : BookVI.Point T} {s d : T} (hs : IsCoatom s)
    (hle : ∀ p, x.φ p → p ≠ ⊤ → p ≤ s) (hd : IsCoatom d) (hφd : x.φ d) : d = s :=
  (hle d hφd hd.1).lt_or_eq.resolve_left fun h => hs.1 (hd.2 s h)

/-! ## What the criterion forbids -/

/-- **Without a coatom, no truth.** -/
theorem not_treatable_of_no_coatom (h : ∀ s : T, ¬ IsCoatom s) (x : BookVI.Point T) :
    ¬ Treatable x.toPointLike := by
  rw [treatable_iff_coatom]
  rintro ⟨s, hs, -⟩
  exact h s hs

/-- **Three coatoms forbid every truth.** -/
theorem not_treatable_of_three_coatoms {a b c : T} (ha : IsCoatom a) (hb : IsCoatom b)
    (hc : IsCoatom c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : BookVI.Point T) :
    ¬ Treatable x.toPointLike := by
  rw [treatable_iff_coatom]
  rintro ⟨s, hs, hφs, hle⟩
  -- Of two distinct coatoms, the point affirms one, which must be `s`.
  have key : ∀ d e, IsCoatom d → IsCoatom e → d ≠ e → d = s ∨ e = s := by
    intro d e hd he hde
    have h : x.φ (s ⊓ d ⊔ s ⊓ e) := by
      rw [← inf_sup_left, coatom_sup_eq_top hd he hde, inf_top_eq]
      exact hφs
    rcases (x.map_sup _ _).1 h with h | h
    · exact Or.inl (coatom_eq_of_affirmed hs hle hd (x.mono inf_le_right h))
    · exact Or.inr (coatom_eq_of_affirmed hs hle he (x.mono inf_le_right h))
  rcases key a b ha hb hab with h1 | h1
  · rcases key b c hb hc hbc with h2 | h2
    · exact hab (h1.trans h2.symm)
    · exact hac (h1.trans h2.symm)
  · rcases key a c ha hc hac with h2 | h2
    · exact hab (h2.trans h1.symm)
    · exact hbc (h1.trans h2.symm)

/-- A world has **at most two coatoms**. -/
def AtMostTwoCoatoms (T : Type*) [Order.Frame T] : Prop :=
  ∀ a b c : T, IsCoatom a → IsCoatom b → IsCoatom c → a = b ∨ a = c ∨ b = c

/-- A world in which some point is treatable has at most two coatoms. -/
theorem atMostTwoCoatoms_of_treatable (x : BookVI.Point T) (hx : Treatable x.toPointLike) :
    AtMostTwoCoatoms T := by
  intro a b c ha hb hc
  by_cases hab : a = b
  · exact Or.inl hab
  by_cases hac : a = c
  · exact Or.inr (Or.inl hac)
  by_cases hbc : b = c
  · exact Or.inr (Or.inr hbc)
  exact absurd hx (not_treatable_of_three_coatoms ha hb hc hab hac hbc x)

/-- A world in which some point is treatable has a degree strictly between `µ`
and `M`: the coatom of the point. -/
theorem exists_intermediate_of_treatable (x : BookVI.Point T)
    (hx : Treatable x.toPointLike) : ∃ p : T, p ≠ ⊥ ∧ p ≠ ⊤ := by
  obtain ⟨s, hs, hφs, -⟩ := (treatable_iff_coatom x).1 hx
  exact ⟨s, fun h => x.not_bot (by rw [← h]; exact hφs), hs.1⟩

/-! ## What the criterion permits -/

/-- **If `M` is isolated from below, every point affirming some non-maximal
degree is treatable.** (For chains this is `linear_treatable_iff`.) -/
theorem treatable_of_isolated (h : sSup (Set.Iio (⊤ : T)) ≠ ⊤) (x : BookVI.Point T)
    (hx : ∃ p, p ≠ ⊤ ∧ x.φ p) : Treatable x.toPointLike := by
  refine ⟨hx, fun hs => h (top_le_iff.1 (hs.symm.le.trans ?_))⟩
  exact sSup_le_sSup fun p hp => lt_top_iff_ne_top.2 hp.1

/-- **Two coatoms covering everything below `M`**: a point that affirms the
first and denies the second is treatable. (Taking `t = µ` covers the case of
a single coatom above everything.) -/
theorem treatable_of_two_coatoms {s t : T} (hs : IsCoatom s)
    (hcover : ∀ p, p ≠ ⊤ → p ≤ s ∨ p ≤ t) (x : BookVI.Point T) (hφs : x.φ s)
    (hφt : ¬ x.φ t) : Treatable x.toPointLike :=
  (treatable_iff_coatom x).2 ⟨s, hs, hφs, fun p hp hp1 =>
    (hcover p hp1).resolve_right fun hpt => hφt (x.mono hpt hp)⟩

/-! ## Exact answers: coatomic worlds with enough points -/

/-- **In a world whose degrees below `M` all lie under coatoms and whose points
separate degrees, a truth is possible iff some degree lies strictly between
`µ` and `M` and there are at most two coatoms.** -/
theorem truth_iff_of_enoughPoints [IsCoatomic T] (hT : BookVI.EnoughPoints T) :
    (∃ x : BookVI.Point T, Treatable x.toPointLike) ↔
      (∃ p : T, p ≠ ⊥ ∧ p ≠ ⊤) ∧ AtMostTwoCoatoms T := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨exists_intermediate_of_treatable x hx, atMostTwoCoatoms_of_treatable x hx⟩
  · rintro ⟨⟨p, hp0, hp1⟩, h2⟩
    obtain ⟨s, hs, hps⟩ := (eq_top_or_exists_le_coatom p).resolve_left hp1
    have hs0 : ¬ s ≤ ⊥ := fun h => hp0 (le_bot_iff.1 (hps.trans h))
    -- `t` is the other coatom if there is one, and `µ` otherwise.
    obtain ⟨t, hst, hcover⟩ : ∃ t, ¬ s ≤ t ∧ ∀ q, q ≠ ⊤ → q ≤ s ∨ q ≤ t := by
      by_cases htwo : ∃ t, IsCoatom t ∧ t ≠ s
      · obtain ⟨t, ht, hts⟩ := htwo
        refine ⟨t, coatom_not_le hs ht (Ne.symm hts), fun q hq => ?_⟩
        obtain ⟨u, hu, hqu⟩ := (eq_top_or_exists_le_coatom q).resolve_left hq
        rcases h2 u s t hu hs ht with h | h | h
        · exact Or.inl (hqu.trans h.le)
        · exact Or.inr (hqu.trans h.le)
        · exact absurd h.symm hts
      · refine ⟨⊥, hs0, fun q hq => Or.inl ?_⟩
        obtain ⟨u, hu, hqu⟩ := (eq_top_or_exists_le_coatom q).resolve_left hq
        by_cases hus : u = s
        · exact hqu.trans hus.le
        · exact (htwo ⟨u, hu, hus⟩).elim
    obtain ⟨x, hφs, hφt⟩ := BookVI.enoughPoints_iff.1 hT s t hst
    exact ⟨x, treatable_of_two_coatoms hs hcover x hφs hφt⟩

/-- **Worlds without infinite descending chains have enough points.** If `a` is
not below `b`, take `j` minimal among the degrees below `a` and not below `b`;
then "at least `j`" is a point. It respects envelopes because `j` is the
envelope of its meets with the enveloped degrees, and those meets that are
strictly smaller than `j` are, by minimality, below `b`. -/
theorem exists_point_of_not_le [WellFoundedLT T] {a b : T} (hab : ¬ a ≤ b) :
    ∃ x : BookVI.Point T, x.φ a ∧ ¬ x.φ b := by
  obtain ⟨j, ⟨hja, hjb⟩, hmin⟩ :=
    (wellFounded_lt (α := T)).has_min {p : T | p ≤ a ∧ ¬ p ≤ b} ⟨a, le_rfl, hab⟩
  have hprime : ∀ B : Set T, j ≤ sSup B → ∃ c ∈ B, j ≤ c := by
    intro B hB
    by_cases hno : ∃ c ∈ B, j ≤ c
    · exact hno
    · refine absurd ?_ hjb
      calc j = j ⊓ sSup B := (inf_eq_left.2 hB).symm
        _ = ⨆ c ∈ B, j ⊓ c := inf_sSup_eq
        _ ≤ b := iSup₂_le fun c hc => by
          have hlt : j ⊓ c < j :=
            lt_of_le_of_ne inf_le_left fun h => hno ⟨c, hc, inf_eq_left.1 h⟩
          by_cases hcb : j ⊓ c ≤ b
          · exact hcb
          · exact absurd hlt (hmin _ ⟨inf_le_left.trans hja, hcb⟩)
  exact ⟨⟨fun p => j ≤ p, fun _ _ => le_inf_iff,
    fun B => ⟨hprime B, fun ⟨_, hc, hjc⟩ => hjc.trans (le_sSup hc)⟩,
    ⟨⟨a, hja⟩, ⟨b, hjb⟩⟩⟩, hja, hjb⟩

theorem enoughPoints_of_wellFoundedLT [WellFoundedLT T] : BookVI.EnoughPoints T :=
  BookVI.enoughPoints_iff.2 fun _ _ hab => exists_point_of_not_le hab

/-- **A finite world admits a truth iff it has a degree strictly between `µ`
and `M` and at most two coatoms.** -/
theorem finite_truth_iff [Finite T] :
    (∃ x : BookVI.Point T, Treatable x.toPointLike) ↔
      (∃ p : T, p ≠ ⊥ ∧ p ≠ ⊤) ∧ AtMostTwoCoatoms T :=
  truth_iff_of_enoughPoints enoughPoints_of_wellFoundedLT

/-! ## An example beyond Boolean algebras and chains

The grid `Fin 3 × Fin 3` measures appearing on two independent three-step
scales. It is neither Boolean nor linear. Its coatoms are `(1, 2)` and
`(2, 1)`, and every degree below `M = (2, 2)` lies under one of them, so it
admits a truth: the point "the second scale is at its maximum". By contrast
the cube `P({0, 1, 2})` (three two-step scales) has three coatoms and no
truth (`Powerset3.not_treatable`). -/

namespace Grid

/-- The grid of two three-step scales. -/
abbrev G := Fin 3 × Fin 3

theorem top_eq : (⊤ : G) = (2, 2) := rfl

theorem fin3_le_one {j : Fin 3} (h : j ≠ 2) : j ≤ 1 := by
  revert h; fin_cases j <;> decide

/-- The point "the second coordinate is maximal". -/
def point : BookVI.Point G where
  φ p := p.2 = 2
  map_inf p q := by
    change min p.2 q.2 = 2 ↔ p.2 = 2 ∧ q.2 = 2
    fin_cases p <;> fin_cases q <;> decide
  map_sSup B := by
    constructor
    · intro h
      by_contra hno
      have hle : sSup B ≤ ((2 : Fin 3), (1 : Fin 3)) :=
        sSup_le fun p hp => ⟨le_top, fin3_le_one fun h2 => hno ⟨p, hp, h2⟩⟩
      have := hle.2
      rw [h] at this
      exact absurd this (by decide)
    · rintro ⟨p, hp, h2⟩
      have h2' : p.2 ≤ (sSup B).2 := (le_sSup hp : p ≤ sSup B).2
      rw [h2] at h2'
      exact le_antisymm (show (sSup B).2 ≤ 2 from le_top) h2'
  surj := ⟨⟨(2, 2), rfl⟩, ⟨(2, 1), by decide⟩⟩

theorem isCoatom_one_two : IsCoatom ((1, 2) : G) := by
  refine ⟨by rw [top_eq]; decide, fun b hb => ?_⟩
  obtain ⟨i, j⟩ := b
  rw [Prod.lt_iff] at hb
  rw [top_eq]
  fin_cases i <;> fin_cases j <;> simp_all

theorem cover (p : G) (hp : p ≠ ⊤) : p ≤ (1, 2) ∨ p ≤ (2, 1) := by
  obtain ⟨i, j⟩ := p
  rw [top_eq] at hp
  fin_cases i <;> fin_cases j <;> simp_all [Prod.le_def]

/-- **The grid admits a truth.** -/
theorem treatable : Treatable point.toPointLike :=
  treatable_of_two_coatoms isCoatom_one_two cover point rfl
    (show ¬ ((1 : Fin 3) = 2) by decide)

end Grid

/-! ## What it means for life -/

section Life

variable {A : Type*} {W : Appearing T A} {ε : A}

/-- **Nobody lives in a world with three coatoms**: in no materialist object
whose trace exists maximally is any element "an active element of the body
for a point the body treats" (p. 508). -/
theorem nobody_lives_of_three_coatoms (hM : W.Materialist) (hε : W.E ε = ⊤) {a b c : T}
    (ha : IsCoatom a) (hb : IsCoatom b) (hc : IsCoatom c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ¬ ∃ y, Lives W ε y := by
  rintro ⟨y, x, hx, -⟩
  exact not_treatable_of_three_coatoms ha hb hc hab hac hbc x (treatable_of_treats hM hε hx)

/-- **Nobody lives in a world without coatoms.** -/
theorem nobody_lives_of_no_coatom (hM : W.Materialist) (hε : W.E ε = ⊤)
    (h : ∀ s : T, ¬ IsCoatom s) : ¬ ∃ y, Lives W ε y := by
  rintro ⟨y, x, hx, -⟩
  exact not_treatable_of_no_coatom h x (treatable_of_treats hM hε hx)

/-- **Life is possible in a finite strict post-evental world iff its
transcendental has a degree strictly between `µ` and `M` and at most two
coatoms.** -/
theorem finite_life_possible_iff [Finite T] (hS : W.StrictMaterialist) (hε : W.E ε = ⊤) :
    (∃ y, Lives W ε y) ↔ (∃ p : T, p ≠ ⊥ ∧ p ≠ ⊤) ∧ AtMostTwoCoatoms T :=
  (life_possible_iff hS hε).trans finite_truth_iff

end Life

/-! ## Spatial worlds: the topology of a `T₁` space -/

section Spaces

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- The point of the world `Opens X` at a place `y` of the space: an open set
is affirmed iff it contains `y`. -/
def placePoint (y : X) : BookVI.Point (Opens X) where
  φ U := y ∈ U
  map_inf _ _ := Iff.rfl
  map_sSup _ := Opens.mem_sSup
  surj := ⟨⟨⊤, trivial⟩, ⟨⊥, fun h => h⟩⟩

variable [T1Space X]

/-- The complement of a place, open in a `T₁` space. -/
def coPlace (y : X) : Opens X := ⟨{y}ᶜ, isOpen_compl_singleton⟩

theorem mem_coPlace {y z : X} : z ∈ coPlace y ↔ z ≠ y := Iff.rfl

/-- In a `T₁` space, an open set misses a place iff it lies in the
complement of that place. -/
theorem le_coPlace_iff {U : Opens X} {y : X} : U ≤ coPlace y ↔ y ∉ U :=
  ⟨fun h hy => h hy rfl, fun h _ hz hzy => h (hzy ▸ hz)⟩

/-- **The complement of a place is a coatom.** -/
theorem isCoatom_coPlace (y : X) : IsCoatom (coPlace y) := by
  refine ⟨fun h => ?_, fun U hU => ?_⟩
  · have hy : y ∈ (⊤ : Opens X) := trivial
    rw [← h] at hy
    exact hy rfl
  · have hyU : y ∈ U := by
      by_contra hy
      exact hU.not_ge (le_coPlace_iff.2 hy)
    refine eq_top_iff.2 fun z _ => ?_
    by_cases hzy : z = y
    · exact hzy ▸ hyU
    · exact hU.le hzy

theorem coPlace_injective : Function.Injective (coPlace (X := X)) := by
  intro y z h
  by_contra hyz
  have : z ∈ coPlace y := Ne.symm hyz
  rw [h] at this
  exact this rfl

/-- **In a `T₁` space with three places, no point of the world is ever
treatable.** -/
theorem t1_no_truth {y₁ y₂ y₃ : X} (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (x : BookVI.Point (Opens X)) : ¬ Treatable x.toPointLike :=
  not_treatable_of_three_coatoms (isCoatom_coPlace y₁) (isCoatom_coPlace y₂)
    (isCoatom_coPlace y₃) (coPlace_injective.ne h12) (coPlace_injective.ne h13)
    (coPlace_injective.ne h23) x

/-- **The topology of a `T₁` space admits a truth iff the space has exactly two
places.** In particular no metric space with three points (the line, the
plane, Cantor space) admits a truth. -/
theorem t1_truth_iff :
    (∃ x : BookVI.Point (Opens X), Treatable x.toPointLike) ↔
      ∃ y₁ y₂ : X, y₁ ≠ y₂ ∧ ∀ z, z = y₁ ∨ z = y₂ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs0, hs1⟩ := exists_intermediate_of_treatable x hx
    have hin : ∃ y₁, y₁ ∈ s := by
      by_contra hno
      exact hs0 (eq_bot_iff.2 fun z hz => hno ⟨z, hz⟩)
    have hout : ∃ y₂, y₂ ∉ s := by
      by_contra hno
      exact hs1 (eq_top_iff.2 fun z _ => by
        by_contra hz
        exact hno ⟨z, hz⟩)
    obtain ⟨y₁, hy₁⟩ := hin
    obtain ⟨y₂, hy₂⟩ := hout
    have h12 : y₁ ≠ y₂ := fun h => hy₂ (h ▸ hy₁)
    refine ⟨y₁, y₂, h12, fun z => ?_⟩
    by_cases hz1 : z = y₁
    · exact Or.inl hz1
    by_cases hz2 : z = y₂
    · exact Or.inr hz2
    exact absurd hx (t1_no_truth h12 (Ne.symm hz1) (Ne.symm hz2) x)
  · rintro ⟨y₁, y₂, h12, hall⟩
    refine ⟨placePoint y₂, treatable_of_two_coatoms (isCoatom_coPlace y₁) (t := coPlace y₂)
      (fun U hU => ?_) (placePoint y₂) (Ne.symm h12) (fun h => h rfl)⟩
    have hmiss : ∃ z, z ∉ U := by
      by_contra hno
      exact hU (eq_top_iff.2 fun z _ => by
        by_contra hz
        exact hno ⟨z, hz⟩)
    obtain ⟨z, hz⟩ := hmiss
    rcases hall z with rfl | rfl
    · exact Or.inl (le_coPlace_iff.2 hz)
    · exact Or.inr (le_coPlace_iff.2 hz)

end Spaces

end BookI

end LogicsOfWorlds
