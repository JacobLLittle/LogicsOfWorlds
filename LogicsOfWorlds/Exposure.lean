import LogicsOfWorlds.WorldTopos
import LogicsOfWorlds.Worlds
import LogicsOfWorlds.Audit

/-!
# Universal exposure and the closure of worlds (Book IV, pp. 316–321, 340–352)

Badiou calls a relation `ρ : (A, α) → (B, β)` **exposed** if some object
`(C, γ)` has relations `f : C → A` and `g : C → B` with `ρ ∘ f = g` (an
*exponent*), and **universally exposed** if some exponent `(U, υ)` is such
that every other exponent `(C, γ)` has exactly one relation `k : C → U` with
`f ∘ k = l` and `g ∘ k = m` (p. 340). A world is **logically complete** if
every relation is universally exposed in it (p. 341), and the "second
fundamental thesis of materialism" is that ontological closure implies
logical completeness: "from the fact that every world is ontologically
closed (its type of infinity is inaccessible) we deduce that it is logically
complete" (p. 341). The appendix (pp. 345–352) proves it by building the
graph `F_ρ`, which needs the product `A × B` to belong to the world
(Lemmas 1–2).

This file checks both halves.

**Part 1 (the logic).** The definition on p. 340 asks for a limit of the
one-arrow diagram `ρ`, and the limit of a single arrow is its source. The
source `(A, α)` with `f = id` and `g = ρ` is a universal exponent of every
relation (`Relation.domain_isUniversalExposition`), so every world, of any
size, is logically complete (`logicallyComplete`). Every universal exponent
is isomorphic to the source by its first leg
(`Relation.IsUniversalExposition.exists_inverse`); in particular Badiou's
graph is the source in disguise (`Relation.toGraph`,
`Relation.toGraph_comp_fst`). The appendix's construction is correct
(`Relation.graph_isUniversalExposition`), but nothing in it depends on the
size of the world. Read charitably, as completeness in the sense of category
theory (all small limits, products included), the thesis holds as well, and
also for every world (`World.hasLimits`, from the sheaf equivalence of
Section 11).

**Part 2 (the sets).** Lemma 1 takes "the union `A ∪ B`" and a separation
from the closure of "an inaccessible infinite level of multiple-being"
(p. 345). Binary union is not among Badiou's closure conditions
(pp. 332–333). For every uncountable strong limit cardinal `κ`, which covers
Badiou's own notion of an inaccessible world (dictionary, p. 581) except
`ℵ₀` and also the standard notion, there is a closed world of cardinality
`κ` containing sets `A`, `B` such that no element of the world contains an
ordered pair `(a, b)` with `a ∈ A`, `b ∈ B`
(`Exposure.exists_closedWorld_without_products`). So `A × B` and the graph
of every function `A → B` are missing from it. The repair is exactly
pairing: a closed world contains all products iff it is closed under pairs
(`Exposure.prod_closed_iff_pair_closed`), and then it contains every graph.
Finally, Badiou's own ordered pair `{a, {a, b}}` is injective, as he says
(by foundation, `Exposure.bpair_inj`), but it lies in
`P(A ∪ P(A ∪ B))`, not in the set `A ∪ P(A ∪ B)` from which Lemma 1
separates it (`Exposure.bpair_not_mem_badiouSet`).
-/

universe u

namespace LogicsOfWorlds

/-! ## Part 1. Universal exposure is the limit of a single arrow -/

section Logic

variable {T : Type u} [Order.Frame T]

/-- A class of objects: what a world counts among its objects. Badiou's own
choice is the class of materialist objects (`objects`), but nothing below
depends on it. -/
abbrev ObjClass (T : Type u) [Order.Frame T] : Type (u + 1) :=
  ∀ C : Type u, Appearing T C → Prop

/-- Badiou's objects: indexed sets satisfying the postulate of materialism
(p. 251). -/
def objects : ObjClass T := fun _ W => W.Materialist

namespace Relation

variable {A B : Type u} {WA : Appearing T A} {WB : Appearing T B}

/-- Equality of composite relations is pointwise. -/
theorem comp_eq_iff {C : Type u} {WC : Appearing T C} (ρ : Relation WA WB)
    (f : Relation WC WA) (g : Relation WC WB) :
    ρ.comp f = g ↔ ∀ c, ρ.toFun (f.toFun c) = g.toFun c :=
  ⟨fun h c => congrFun (congrArg Relation.toFun h) c, fun h => ext' (funext h)⟩

/-- **Exposition** (p. 340): relations `f : C → A` and `g : C → B` with
`ρ ∘ f = g`; the object `C` is an *exponent* of `ρ`. -/
def IsExposition (ρ : Relation WA WB) {C : Type u} {WC : Appearing T C}
    (f : Relation WC WA) (g : Relation WC WB) : Prop :=
  ρ.comp f = g

/-- **Universal exposition** (p. 340), among the objects of `Obj`: the
exponent `U` belongs to `Obj`, and every exponent `C` in `Obj` has exactly one
relation `k : C → U` with `f ∘ k = l` and `g ∘ k = m`. -/
def IsUniversalExposition (Obj : ObjClass T) (ρ : Relation WA WB) {U : Type u}
    {WU : Appearing T U} (f : Relation WU WA) (g : Relation WU WB) : Prop :=
  Obj U WU ∧ ρ.IsExposition f g ∧
    ∀ (C : Type u) (WC : Appearing T C), Obj C WC →
      ∀ (l : Relation WC WA) (m : Relation WC WB), ρ.IsExposition l m →
        ∃! k : Relation WC WU, f.comp k = l ∧ g.comp k = m

/-- `ρ` is **universally exposed** in `Obj` (p. 340). -/
def UniversallyExposed (Obj : ObjClass T) (ρ : Relation WA WB) : Prop :=
  ∃ (U : Type u) (WU : Appearing T U) (f : Relation WU WA) (g : Relation WU WB),
    ρ.IsUniversalExposition Obj f g

/-- The source with `id` and `ρ` is an exposition of `ρ`. -/
theorem isExposition_id (ρ : Relation WA WB) : ρ.IsExposition (idRel WA) ρ := ext' rfl

/-- **The source is a universal exponent.** For every relation
`ρ : (A, α) → (B, β)` and every class of objects containing `(A, α)`, the
triangle `(A, id, ρ)` is a universal exposition of `ρ`: an exponent
`(C, l, m)` factors through it by `k = l`, and only by `l`, since
`id ∘ k = l` forces `k = l`. -/
theorem domain_isUniversalExposition (Obj : ObjClass T) (hA : Obj A WA)
    (ρ : Relation WA WB) : ρ.IsUniversalExposition Obj (idRel WA) ρ :=
  ⟨hA, ρ.isExposition_id, fun _ _ _ l _ hlm =>
    ⟨l, ⟨ext' rfl, hlm⟩, fun _ hk => ext' (congrArg Relation.toFun hk.1)⟩⟩

/-- Every relation whose source is in `Obj` is universally exposed in `Obj`. -/
theorem universallyExposed (Obj : ObjClass T) (hA : Obj A WA) (ρ : Relation WA WB) :
    ρ.UniversallyExposed Obj :=
  ⟨A, WA, idRel WA, ρ, domain_isUniversalExposition Obj hA ρ⟩

/-- **Every universal exponent is the source.** If `(U, f, g)` is a
universal exposition of `ρ` in a class containing the source, then
`f : U → A` is an isomorphism of objects: some relation `k : A → U` is a
two-sided inverse of `f`, and `g ∘ k = ρ`. -/
theorem IsUniversalExposition.exists_inverse {Obj : ObjClass T} (hA : Obj A WA)
    {ρ : Relation WA WB} {U : Type u} {WU : Appearing T U} {f : Relation WU WA}
    {g : Relation WU WB} (h : ρ.IsUniversalExposition Obj f g) :
    ∃ k : Relation WA WU, f.comp k = idRel WA ∧ k.comp f = idRel WU ∧ g.comp k = ρ := by
  obtain ⟨hU, hfg, huniv⟩ := h
  obtain ⟨k, ⟨hk1, hk2⟩, -⟩ := huniv A WA hA (idRel WA) ρ ρ.isExposition_id
  obtain ⟨k', -, hk'⟩ := huniv U WU hU f g hfg
  have h1 : f.comp (k.comp f) = f :=
    ext' (funext fun x => congrFun (congrArg Relation.toFun hk1) (f.toFun x))
  have h2 : g.comp (k.comp f) = g :=
    ext' (funext fun x => (congrFun (congrArg Relation.toFun hk2) (f.toFun x)).trans
      (congrFun (congrArg Relation.toFun hfg) x))
  have e1 : k.comp f = k' := hk' _ ⟨h1, h2⟩
  have e2 : idRel WU = k' := hk' _ ⟨ext' rfl, ext' rfl⟩
  exact ⟨k, hk1, e1.trans e2.symm, hk2⟩

/-! ### Badiou's graph is the source in disguise -/

/-- `a ↦ (a, ρ a)` is a relation from the source to the graph `F_ρ` with
identity `α ∩ β` (Lemma 3, p. 346). No hypothesis is needed. -/
def toGraph (ρ : Relation WA WB) : Relation WA ρ.graphApp where
  toFun a := ⟨(a, ρ.toFun a), rfl⟩
  map_E a := by
    change WA.E a ⊓ WB.E (ρ.toFun a) = WA.E a
    rw [ρ.map_E, inf_idem]
  map_loc a b p h := by
    have hB := ρ.map_loc a b p h
    funext q
    have h1 := congrFun h q.val.1
    have h2 := congrFun hB q.val.2
    simp only [Appearing.atomOf, Appearing.loc] at h1 h2 ⊢
    change WA.Id b q.val.1 ⊓ WB.Id (ρ.toFun b) q.val.2 =
      WA.Id a q.val.1 ⊓ WB.Id (ρ.toFun a) q.val.2 ⊓ p
    rw [h1, h2]
    ac_nf

/-- The first projection undoes `toGraph`. -/
theorem fst_comp_toGraph (hM : WA.Materialist) (ρ : Relation WA WB) :
    (ρ.fst hM).comp ρ.toGraph = idRel WA := ext' rfl

/-- `toGraph` undoes the first projection: `F_ρ ≅ A` as objects. -/
theorem toGraph_comp_fst (hM : WA.Materialist) (ρ : Relation WA WB) :
    ρ.toGraph.comp (ρ.fst hM) = idRel ρ.graphApp :=
  ext' (funext fun q => Subtype.ext (Prod.ext rfl q.property.symm))

/-- Under the isomorphism, the second projection is `ρ` itself. -/
theorem snd_comp_toGraph (hM : WA.Materialist) (ρ : Relation WA WB) :
    (ρ.snd hM).comp ρ.toGraph = ρ := ext' rfl

/-- Badiou's Lemma 6 (pp. 351–352) in the terms of p. 340: the graph with its
two projections is a universal exposition of `ρ`, in any class of objects
that contains it. -/
theorem graph_isUniversalExposition (hM : WA.Materialist) (Obj : ObjClass T)
    (ρ : Relation WA WB) (hG : Obj ρ.Graph ρ.graphApp) :
    ρ.IsUniversalExposition Obj (ρ.fst hM) (ρ.snd hM) := by
  refine ⟨hG, ext' (funext fun q => q.property.symm), fun C WC _ l m hlm => ?_⟩
  obtain ⟨k, hk, huniq⟩ :=
    ρ.universal l m (fun c => congrFun (congrArg Relation.toFun hlm) c)
  refine ⟨k, ⟨ext' (funext fun c => congrArg Prod.fst (hk c)),
    ext' (funext fun c => congrArg Prod.snd (hk c))⟩, fun k' hk' => ext' ?_⟩
  exact huniq k'.toFun (fun c => congrFun (congrArg Relation.toFun hk'.1) c)
    (fun c => congrFun (congrArg Relation.toFun hk'.2) c)

end Relation

/-- A world, viewed as a class of objects, is **logically complete** if every
relation between two of its objects is universally exposed in it (p. 341). -/
def LogicallyComplete (Obj : ObjClass T) : Prop :=
  ∀ (A B : Type u) (WA : Appearing T A) (WB : Appearing T B), Obj A WA → Obj B WB →
    ∀ ρ : Relation WA WB, ρ.UniversallyExposed Obj

/-- **Every world is logically complete**, whatever its objects and whatever
its size: the "second fundamental thesis of materialism" (p. 341) needs no
hypothesis on the world at all. -/
theorem logicallyComplete (Obj : ObjClass T) : LogicallyComplete Obj :=
  fun _ _ _ _ hA _ ρ => ρ.universallyExposed Obj hA

/-- In particular for Badiou's own objects, those satisfying the postulate. -/
theorem objects_logicallyComplete : LogicallyComplete (objects (T := T)) :=
  logicallyComplete _

/-- **The charitable reading.** In category theory a category is *complete*
when every small diagram has a limit; a single arrow is the trivial case
defined on p. 340, and the appendix's product `A × B` is the next one. Read
this way, logical completeness holds too, and again for every world whatever
its size: the category of a world, with relations taken up to atoms, is
equivalent to a category of sheaves (`World.equivSheaf`, Section 11), and
sheaf categories have all limits. -/
theorem World.hasLimits : CategoryTheory.Limits.HasLimitsOfSize.{u, u} (World T) :=
  CategoryTheory.Adjunction.has_limits_of_equivalence (World.equivSheaf (T := T)).functor

end Logic

/-! ## Part 2. The set-theoretic half: products need pairing

Badiou's closure conditions (pp. 332–333) are transitivity, dissemination `⋃`
and totalization `P` (`IsClosedWorld`, `Worlds.lean`). Separation within an
element of the world comes for free (`IsClosedWorld.mem_of_subset`). Binary
union, which Lemma 1 uses, does not. -/

open ZFSet Cardinal Ordinal

namespace IsClosedWorld

variable {m m₁ m₂ : ZFSet.{u}}

/-- Separation is automatic: a subset of an element of a closed world is an
element of it (it lies in the power set of that element). -/
theorem mem_of_subset (hm : IsClosedWorld m) {X Y : ZFSet.{u}} (hX : X ∈ m) (h : Y ⊆ X) :
    Y ∈ m :=
  hm.transitive.mem_trans (mem_powerset.2 h) (hm.powerset_mem X hX)

/-- A closed world contains the singleton of each of its elements
(`{a} ⊆ P(a)`). -/
theorem singleton_mem (hm : IsClosedWorld m) {a : ZFSet.{u}} (ha : a ∈ m) :
    ({a} : ZFSet.{u}) ∈ m :=
  hm.mem_of_subset (hm.powerset_mem a ha) fun x hx => by
    rw [mem_singleton.1 hx]
    exact mem_powerset.2 fun _ h => h

/-- The union of two closed worlds is a closed world. -/
theorem union (h₁ : IsClosedWorld m₁) (h₂ : IsClosedWorld m₂) : IsClosedWorld (m₁ ∪ m₂) where
  transitive := h₁.transitive.union h₂.transitive
  sUnion_mem A hA := by
    rcases mem_union.1 hA with h | h
    · exact mem_union.2 (Or.inl (h₁.sUnion_mem A h))
    · exact mem_union.2 (Or.inr (h₂.sUnion_mem A h))
  powerset_mem A hA := by
    rcases mem_union.1 hA with h | h
    · exact mem_union.2 (Or.inl (h₁.powerset_mem A h))
    · exact mem_union.2 (Or.inr (h₂.powerset_mem A h))

/-- A union of closed worlds is a closed world. -/
theorem iUnion {ι : Type*} [Small.{u} ι] {f : ι → ZFSet.{u}} (h : ∀ i, IsClosedWorld (f i)) :
    IsClosedWorld (⋃ i, f i) where
  transitive := IsTransitive.iUnion fun i => (h i).transitive
  sUnion_mem A hA := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hA
    exact mem_iUnion.2 ⟨i, (h i).sUnion_mem A hi⟩
  powerset_mem A hA := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hA
    exact mem_iUnion.2 ⟨i, (h i).powerset_mem A hi⟩

/-- **The cross pair.** If `a` lies in `m₁` but not `m₂`, and `b` in `m₂` but
not `m₁`, then `{a, b}` is in neither: the union of two closed worlds is a
closed world that need not be closed under pairs. -/
theorem pair_not_mem_union (h₁ : IsClosedWorld m₁) (h₂ : IsClosedWorld m₂) {a b : ZFSet.{u}}
    (ha : a ∉ m₂) (hb : b ∉ m₁) : ({a, b} : ZFSet.{u}) ∉ m₁ ∪ m₂ := by
  intro h
  rcases mem_union.1 h with h | h
  · exact hb (h₁.transitive.mem_trans (mem_pair.2 (Or.inr rfl)) h)
  · exact ha (h₂.transitive.mem_trans (mem_pair.2 (Or.inl rfl)) h)

/-- With pairs, a closed world has binary unions (`A ∪ B = ⋃{A, B}`). -/
theorem union_mem_of_pair_closed (hm : IsClosedWorld m)
    (hpair : ∀ a ∈ m, ∀ b ∈ m, ({a, b} : ZFSet.{u}) ∈ m) {A B : ZFSet.{u}} (hA : A ∈ m)
    (hB : B ∈ m) : A ∪ B ∈ m := by
  rw [← sUnion_pair]
  exact hm.sUnion_mem _ (hpair A hA B hB)

end IsClosedWorld

namespace Exposure

/-- `{a, b}` is an element of the Kuratowski pair `(a, b) = {{a}, {a, b}}`. -/
theorem doubleton_mem_pair (a b : ZFSet.{u}) : ({a, b} : ZFSet.{u}) ∈ pair a b :=
  mem_pair.2 (Or.inr rfl)

/-- The Kuratowski pair of `a ∈ A` and `b ∈ B` lies in `P(P(A ∪ B))`. -/
theorem pair_mem_powerset_powerset {A B a b : ZFSet.{u}} (ha : a ∈ A) (hb : b ∈ B) :
    pair a b ∈ powerset (powerset (A ∪ B)) := by
  rw [mem_powerset]
  intro z hz
  rw [mem_powerset]
  rcases mem_pair.1 hz with rfl | rfl
  · intro w hw
    rw [mem_singleton.1 hw]
    exact mem_union.2 (Or.inl ha)
  · intro w hw
    rcases mem_pair.1 hw with rfl | rfl
    · exact mem_union.2 (Or.inl ha)
    · exact mem_union.2 (Or.inr hb)

/-- **Lemma 1 holds exactly in the worlds closed under pairs.** A closed
world contains the product of any two of its elements iff it contains the
pair of any two of its elements. -/
theorem prod_closed_iff_pair_closed {m : ZFSet.{u}} (hm : IsClosedWorld m) :
    (∀ A ∈ m, ∀ B ∈ m, prod A B ∈ m) ↔ ∀ a ∈ m, ∀ b ∈ m, ({a, b} : ZFSet.{u}) ∈ m := by
  constructor
  · intro h a ha b hb
    have hp : pair a b ∈ prod {a} {b} :=
      pair_mem_prod.2 ⟨mem_singleton.2 rfl, mem_singleton.2 rfl⟩
    exact hm.transitive.mem_trans (doubleton_mem_pair a b) (hm.transitive.mem_trans hp
      (h _ (hm.singleton_mem ha) _ (hm.singleton_mem hb)))
  · intro h A hA B hB
    have hAB := hm.union_mem_of_pair_closed h hA hB
    exact hm.mem_of_subset (hm.powerset_mem _ (hm.powerset_mem _ hAB)) fun z hz => by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hz
      exact pair_mem_powerset_powerset ha hb

/-- The set-theoretic graph `F_f = {(a, f a) | a ∈ A}` of a function between
the members of two sets (Lemma 2, p. 346). -/
noncomputable def graphSet {A B : ZFSet.{u}} (f : A → B) : ZFSet.{u} :=
  range fun a : A => pair a.val (f a).val

theorem pair_mem_graphSet {A B : ZFSet.{u}} (f : A → B) (a : A) :
    pair a.val (f a).val ∈ graphSet f :=
  mem_range_self a

theorem graphSet_subset_prod {A B : ZFSet.{u}} (f : A → B) : graphSet f ⊆ prod A B := by
  intro z hz
  obtain ⟨a, rfl⟩ := mem_range.1 hz
  exact pair_mem_prod.2 ⟨a.property, (f a).property⟩

/-- **The repair.** In a closed world closed under pairs, the product of two
objects and the graph of every function between them belong to the world. -/
theorem graphSet_mem_of_pair_closed {m : ZFSet.{u}} (hm : IsClosedWorld m)
    (hpair : ∀ a ∈ m, ∀ b ∈ m, ({a, b} : ZFSet.{u}) ∈ m) {A B : ZFSet.{u}} (hA : A ∈ m)
    (hB : B ∈ m) (f : A → B) : graphSet f ∈ m :=
  hm.mem_of_subset ((prod_closed_iff_pair_closed hm).2 hpair A hA B hB) (graphSet_subset_prod f)

/-! ### Badiou's ordered pair -/

/-- Badiou's ordered pair `(a, b) = {a, {a, b}}` (p. 345). -/
def bpair (a b : ZFSet.{u}) : ZFSet.{u} := {a, {a, b}}

theorem doubleton_mem_bpair (a b : ZFSet.{u}) : ({a, b} : ZFSet.{u}) ∈ bpair a b :=
  mem_pair.2 (Or.inr rfl)

/-- **Badiou's exercise** (p. 346): "if `{a,{a, b}} = {c,{c, d}}`, then it must
necessarily be the case that `a = c` and `b = d`". True; the proof uses
foundation, to exclude `a = {c, d}` and `c = {a, b}`. -/
theorem bpair_inj {a b c d : ZFSet.{u}} (h : bpair a b = bpair c d) : a = c ∧ b = d := by
  have hac : a = c := by
    have ha : a ∈ bpair c d := h ▸ mem_pair.2 (Or.inl rfl)
    rcases mem_pair.1 ha with hac | hac
    · exact hac
    · exfalso
      have hc : c ∈ bpair a b := h.symm ▸ mem_pair.2 (Or.inl rfl)
      have hca : c ∈ a := by rw [hac]; exact mem_pair.2 (Or.inl rfl)
      rcases mem_pair.1 hc with hc | hc
      · rw [hc] at hca
        exact mem_irrefl a hca
      · have hac' : a ∈ c := by rw [hc]; exact mem_pair.2 (Or.inl rfl)
        exact mem_asymm hac' hca
  subst hac
  refine ⟨rfl, ?_⟩
  have hb : ({a, b} : ZFSet.{u}) ∈ bpair a d := h ▸ doubleton_mem_bpair a b
  rcases mem_pair.1 hb with hb | hb
  · have : a ∈ ({a, b} : ZFSet.{u}) := mem_pair.2 (Or.inl rfl)
    rw [hb] at this
    exact absurd this (mem_irrefl a)
  · have hb' : b ∈ ({a, d} : ZFSet.{u}) := by rw [← hb]; exact mem_pair.2 (Or.inr rfl)
    rcases mem_pair.1 hb' with hb' | hb'
    · have hd : d ∈ ({a, b} : ZFSet.{u}) := by rw [hb]; exact mem_pair.2 (Or.inr rfl)
      rcases mem_pair.1 hd with hd | hd
      · exact hb'.trans hd.symm
      · exact hd.symm
    · exact hb'

/-- Badiou's pairs of elements of `A` and `B` are subsets of `A ∪ P(A ∪ B)`,
hence elements of its power set. -/
theorem bpair_mem_powerset {A B a b : ZFSet.{u}} (ha : a ∈ A) (hb : b ∈ B) :
    bpair a b ∈ powerset (A ∪ powerset (A ∪ B)) := by
  rw [mem_powerset]
  intro z hz
  rcases mem_pair.1 hz with rfl | rfl
  · exact mem_union.2 (Or.inl ha)
  · refine mem_union.2 (Or.inr (mem_powerset.2 fun w hw => ?_))
    rcases mem_pair.1 hw with rfl | rfl
    · exact mem_union.2 (Or.inl ha)
    · exact mem_union.2 (Or.inr hb)

/-- **The slip in Lemma 1.** Badiou separates the pairs "within the set
`A ∪ (P(A ∪ B))`" (p. 345). They are not elements of that set: already for
`A = B = {∅}`, the pair `{∅, {∅}}` of `∅` with itself is not. -/
theorem bpair_not_mem_badiouSet :
    bpair (∅ : ZFSet.{u}) ∅ ∉ ({∅} : ZFSet.{u}) ∪ powerset ({∅} ∪ {∅}) := by
  intro h
  rcases mem_union.1 h with h | h
  · have e : bpair (∅ : ZFSet.{u}) ∅ = ∅ := mem_singleton.1 h
    have : (∅ : ZFSet.{u}) ∈ bpair (∅ : ZFSet.{u}) ∅ := mem_pair.2 (Or.inl rfl)
    rw [e] at this
    exact notMem_empty _ this
  · have h' := mem_powerset.1 h (doubleton_mem_bpair ∅ ∅)
    have e : ({∅, ∅} : ZFSet.{u}) = ∅ := by
      rcases mem_union.1 h' with h' | h' <;> exact mem_singleton.1 h'
    have : (∅ : ZFSet.{u}) ∈ ({∅, ∅} : ZFSet.{u}) := mem_pair.2 (Or.inl rfl)
    rw [e] at this
    exact notMem_empty _ this

/-- Badiou's product `A ⋅ B`, separated from the right set. -/
noncomputable def bprod (A B : ZFSet.{u}) : ZFSet.{u} :=
  (powerset (A ∪ powerset (A ∪ B))).sep fun z => ∃ a ∈ A, ∃ b ∈ B, z = bpair a b

theorem mem_bprod {A B z : ZFSet.{u}} : z ∈ bprod A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = bpair a b := by
  refine mem_sep.trans ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact bpair_mem_powerset ha hb

/-- Lemma 1 in Badiou's encoding, repaired: in a closed world closed under
pairs, `A ⋅ B` belongs to the world. -/
theorem bprod_mem_of_pair_closed {m : ZFSet.{u}} (hm : IsClosedWorld m)
    (hpair : ∀ a ∈ m, ∀ b ∈ m, ({a, b} : ZFSet.{u}) ∈ m) {A B : ZFSet.{u}} (hA : A ∈ m)
    (hB : B ∈ m) : bprod A B ∈ m := by
  have h1 := hm.union_mem_of_pair_closed hpair hA hB
  have h2 := hm.union_mem_of_pair_closed hpair hA (hm.powerset_mem _ h1)
  exact hm.mem_of_subset (hm.powerset_mem _ h2) fun z hz => (mem_sep.1 hz).1

/-! ### The closed world `L(x) = ⋃ₖ Pᵏ(x)` -/

theorem isTransitive_iterate_powerset {x : ZFSet.{u}} (hx : x.IsTransitive) :
    ∀ k : ℕ, (powerset^[k] x).IsTransitive
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (isTransitive_iterate_powerset hx k).powerset

theorem iterate_powerset_mono {x : ZFSet.{u}} (hx : x.IsTransitive) {j k : ℕ} (h : j ≤ k) :
    powerset^[j] x ⊆ powerset^[k] x := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih =>
    intro y hy
    rw [Function.iterate_succ_apply']
    exact (isTransitive_iterate_powerset hx _).subset_powerset (ih hy)

/-- `L(x)`: the union of the finite iterated power sets of `x`. -/
noncomputable def L (x : ZFSet.{u}) : ZFSet.{u} := ⋃ k : ℕ, powerset^[k] x

theorem mem_L {x y : ZFSet.{u}} : y ∈ L x ↔ ∃ k : ℕ, y ∈ powerset^[k] x := mem_iUnion

theorem subset_L (x : ZFSet.{u}) : x ⊆ L x := fun _ h => mem_L.2 ⟨0, h⟩

theorem self_mem_L (x : ZFSet.{u}) : x ∈ L x :=
  mem_L.2 ⟨1, mem_powerset.2 fun _ h => h⟩

/-- For transitive `x`, `L(x)` is a closed world. -/
theorem isClosedWorld_L {x : ZFSet.{u}} (hx : x.IsTransitive) : IsClosedWorld (L x) where
  transitive := IsTransitive.iUnion fun k => isTransitive_iterate_powerset hx k
  sUnion_mem A hA := by
    obtain ⟨k, hk⟩ := mem_L.1 hA
    have htr := isTransitive_iterate_powerset hx k
    refine mem_L.2 ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply', mem_powerset]
    intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_sUnion.1 hz
    exact htr.mem_trans hzw (htr.mem_trans hw hk)
  powerset_mem A hA := by
    obtain ⟨k, hk⟩ := mem_L.1 hA
    have htr := isTransitive_iterate_powerset hx k
    refine mem_L.2 ⟨k + 1 + 1, ?_⟩
    rw [Function.iterate_succ_apply', mem_powerset]
    intro B hB
    rw [Function.iterate_succ_apply', mem_powerset]
    exact fun z hz => htr.mem_trans (mem_powerset.1 hB hz) hk

/-- `L(x)` is closed under pairs (it is the union of an increasing chain). -/
theorem pair_mem_L {x a b : ZFSet.{u}} (hx : x.IsTransitive) (ha : a ∈ L x) (hb : b ∈ L x) :
    ({a, b} : ZFSet.{u}) ∈ L x := by
  obtain ⟨i, hi⟩ := mem_L.1 ha
  obtain ⟨j, hj⟩ := mem_L.1 hb
  refine mem_L.2 ⟨max i j + 1, ?_⟩
  rw [Function.iterate_succ_apply', mem_powerset]
  intro z hz
  rcases mem_pair.1 hz with rfl | rfl
  · exact iterate_powerset_mono hx (le_max_left i j) hi
  · exact iterate_powerset_mono hx (le_max_right i j) hj

/-- **Descending chains.** If `z₀ ∈ z₁ ∈ z₂ ∈ ⋯` and `zₖ ∈ Pᵏ(x)`, then
`z₀ ∈ x`: each power set step can only be undone one membership at a time. -/
theorem chain_mem {x : ZFSet.{u}} (z : ℕ → ZFSet.{u}) (hz : ∀ j, z j ∈ z (j + 1)) :
    ∀ k : ℕ, z k ∈ powerset^[k] x → z 0 ∈ x
  | 0, h => h
  | k + 1, h => by
    rw [Function.iterate_succ_apply', mem_powerset] at h
    exact chain_mem z hz k (h (hz k))

/-- So a set containing an infinite chain `z₀ ∈ z₁ ∈ ⋯` with `z₀ ∉ x` is not in
`L(x)`. -/
theorem not_mem_L {x y : ZFSet.{u}} (hx : x.IsTransitive) (z : ℕ → ZFSet.{u})
    (hz : ∀ j, z j ∈ z (j + 1)) (hy : ∀ j, z j ∈ y) (h0 : z 0 ∉ x) : y ∉ L x := fun h => by
  obtain ⟨k, hk⟩ := mem_L.1 h
  exact h0 (chain_mem z hz k ((isTransitive_iterate_powerset hx k).mem_trans (hy k) hk))

/-! ### Two closed worlds that do not meet: Zermelo's numerals and the ordinals -/

/-- Zermelo's numerals `∅, {∅}, {{∅}}, …`. -/
def zer : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => {zer n}

/-- The set of Zermelo's numerals. -/
noncomputable def zermelo : ZFSet.{u} := range zer

theorem zer_mem_zermelo (n : ℕ) : zer n ∈ (zermelo : ZFSet.{u}) := by
  unfold zermelo
  exact mem_range_self (f := (zer : ℕ → ZFSet.{u})) n

theorem isTransitive_zermelo : (zermelo : ZFSet.{u}).IsTransitive := by
  intro y hy w hw
  obtain ⟨n, rfl⟩ := mem_range.1 hy
  cases n with
  | zero => exact absurd hw (notMem_empty w)
  | succ n =>
    rw [mem_singleton.1 hw]
    exact zer_mem_zermelo n

/-- `{{∅}}` is not transitive, so it is not an ordinal. -/
theorem zer_two_not_isTransitive : ¬ (zer 2 : ZFSet.{u}).IsTransitive := by
  intro h
  have h01 : (zer 0 : ZFSet.{u}) ∈ zer 1 := mem_singleton.2 rfl
  have h12 : (zer 1 : ZFSet.{u}) ∈ zer 2 := mem_singleton.2 rfl
  have e : (zer 0 : ZFSet.{u}) = zer 1 := mem_singleton.1 (h.mem_trans h01 h12)
  rw [← e] at h01
  exact mem_irrefl _ h01

/-- The von Neumann `2 = {∅, {∅}}` is not a Zermelo numeral. -/
theorem toZFSet_two_not_mem_zermelo :
    ((2 : ℕ) : Ordinal.{u}).toZFSet ∉ (zermelo : ZFSet.{u}) := by
  intro h
  obtain ⟨n, hn⟩ := mem_range.1 h
  have h0 : ((0 : ℕ) : Ordinal.{u}).toZFSet ∈ zer n :=
    hn ▸ toZFSet_mem_toZFSet_iff.2 (Nat.cast_lt.2 (by omega))
  have h1 : ((1 : ℕ) : Ordinal.{u}).toZFSet ∈ zer n :=
    hn ▸ toZFSet_mem_toZFSet_iff.2 (Nat.cast_lt.2 (by omega))
  cases n with
  | zero => exact notMem_empty _ h0
  | succ n =>
    have e := (mem_singleton.1 h0).trans (mem_singleton.1 h1).symm
    exact absurd (Nat.cast_injective (toZFSet_injective e)) (by omega)

/-- No ordinal's world `L(α)` contains the set of Zermelo numerals. -/
theorem zermelo_not_mem_L_toZFSet (o : Ordinal.{u}) : (zermelo : ZFSet.{u}) ∉ L o.toZFSet :=
  not_mem_L (isOrdinal_toZFSet o).isTransitive (fun j => zer (j + 2))
    (fun _ => mem_singleton.2 rfl) (fun _ => zer_mem_zermelo _)
    (fun h => zer_two_not_isTransitive ((isOrdinal_toZFSet o).mem h).isTransitive)

/-- The world of the Zermelo numerals does not contain `ω`. -/
theorem omega_not_mem_L_zermelo : (ω : Ordinal.{u}).toZFSet ∉ L (zermelo : ZFSet.{u}) :=
  not_mem_L isTransitive_zermelo (fun j => ((j + 2 : ℕ) : Ordinal.{u}).toZFSet)
    (fun _ => toZFSet_mem_toZFSet_iff.2 (Nat.cast_lt.2 (by omega)))
    (fun _ => toZFSet_mem_toZFSet_iff.2 (natCast_lt_omega0 _))
    toZFSet_two_not_mem_zermelo

/-- `M(κ)`: the union of the closed worlds `L(α)` of the ordinals `α < κ`. -/
noncomputable def M (κ : Cardinal.{u}) : ZFSet.{u} := ⋃ α : Set.Iio κ.ord, L α.val.toZFSet

theorem isClosedWorld_M (κ : Cardinal.{u}) : IsClosedWorld (M κ) :=
  IsClosedWorld.iUnion fun α => isClosedWorld_L (isOrdinal_toZFSet α.val).isTransitive

theorem zermelo_not_mem_M (κ : Cardinal.{u}) : (zermelo : ZFSet.{u}) ∉ M κ := fun h => by
  obtain ⟨α, hα⟩ := mem_iUnion.1 h
  exact zermelo_not_mem_L_toZFSet α.val hα

/-- The world: `L(zermelo) ∪ M(κ)`. -/
noncomputable def world (κ : Cardinal.{u}) : ZFSet.{u} := L zermelo ∪ M κ

theorem isClosedWorld_world (κ : Cardinal.{u}) : IsClosedWorld (world κ) :=
  (isClosedWorld_L isTransitive_zermelo).union (isClosedWorld_M κ)

/-! ### The size of the world -/

theorem card_iterate_powerset_lt {κ : Cardinal.{u}} (hκ : IsStrongLimit κ) {x : ZFSet.{u}}
    (hx : card x < κ) : ∀ k : ℕ, card (powerset^[k] x) < κ
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply', card_powerset]
    exact hκ.isStrongPrelimit (card_iterate_powerset_lt hκ hx k)

theorem card_L_le {κ : Cardinal.{u}} (hκ : IsStrongLimit κ) (hω : ℵ₀ ≤ κ) {x : ZFSet.{u}}
    (hx : card x < κ) : card (L x) ≤ κ := by
  have h := lift_card_iUnion_le_sum_card (f := fun k : ℕ => powerset^[k] x)
  rw [Cardinal.lift_uzero] at h
  refine h.trans ((sum_le_sum _ (fun _ => κ) fun k =>
    (card_iterate_powerset_lt hκ hx k).le).trans ?_)
  rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero,
    aleph0_mul_eq hω]

theorem card_M_le {κ : Cardinal.{u}} (hκ : IsStrongLimit κ) (hω : ℵ₀ ≤ κ) :
    card (M κ) ≤ κ := by
  have h := lift_card_iUnion_le_sum_card (f := fun α : Set.Iio κ.ord => L α.val.toZFSet)
  have h2 : (sum fun α : Set.Iio κ.ord => card (L α.val.toZFSet)) ≤
      sum fun _ : Set.Iio κ.ord => κ :=
    sum_le_sum _ _ fun α => card_L_le hκ hω (by rw [card_toZFSet]; exact lt_ord.1 α.property)
  rw [Cardinal.sum_const, Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_lift,
    ← Cardinal.lift_mul, mul_eq_self hω] at h2
  exact Cardinal.lift_le.1 (h.trans h2)

theorem le_card_M {κ : Cardinal.{u}} (hκ : IsStrongLimit κ) : κ ≤ card (M κ) := by
  refine not_lt.1 fun h => ?_
  have hc : (2 : Cardinal.{u}) ^ card (M κ) < κ := hκ.isStrongPrelimit h
  have hsub : ((2 : Cardinal.{u}) ^ card (M κ)).ord.toZFSet ⊆ M κ := fun y hy =>
    mem_iUnion.2 ⟨⟨_, ord_lt_ord.2 hc⟩, subset_L _ hy⟩
  have := card_mono hsub
  rw [card_toZFSet, Cardinal.card_ord] at this
  exact absurd this (not_le.2 (cantor _))

theorem card_zermelo_le : card (zermelo : ZFSet.{u}) ≤ ℵ₀ := by
  have h := lift_card_range_le (f := (zer : ℕ → ZFSet.{u}))
  rw [Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0] at h
  exact h

/-- The world `L(zermelo) ∪ M(κ)` has exactly `κ` elements. -/
theorem card_world {κ : Cardinal.{u}} (hκ : IsStrongLimit κ) (hω : ℵ₀ < κ) :
    card (world κ) = κ := by
  refine le_antisymm ?_ ((le_card_M hκ).trans (card_mono fun y hy => mem_union.2 (Or.inr hy)))
  calc card (world κ) ≤ card (L zermelo) + card (M κ) := card_union_le
    _ ≤ κ + κ := add_le_add (card_L_le hκ hω.le (card_zermelo_le.trans_lt hω))
        (card_M_le hκ hω.le)
    _ = κ := add_eq_self hω.le

/-! ### Two objects whose product is missing -/

/-- `A = {zermelo, {zermelo}}`, a set of the world `L(zermelo)`. -/
noncomputable def setA : ZFSet.{u} := {zermelo, {zermelo}}

/-- `B = {ω, {ω}}`, a set of the world `M(κ)`. -/
noncomputable def setB : ZFSet.{u} := {(ω : Ordinal.{u}).toZFSet, {(ω : Ordinal.{u}).toZFSet}}

theorem setA_mem_L : (setA : ZFSet.{u}) ∈ L zermelo :=
  pair_mem_L isTransitive_zermelo (self_mem_L _)
    ((isClosedWorld_L isTransitive_zermelo).singleton_mem (self_mem_L _))

theorem setB_mem_M {κ : Cardinal.{u}} (hω : ℵ₀ < κ) : (setB : ZFSet.{u}) ∈ M κ := by
  have hω' : (ω : Ordinal.{u}) < κ.ord := lt_ord.2 (by rwa [card_omega0])
  have htr := (isOrdinal_toZFSet (ω : Ordinal.{u})).isTransitive
  exact mem_iUnion.2 ⟨⟨ω, hω'⟩, pair_mem_L htr (self_mem_L _)
    ((isClosedWorld_L htr).singleton_mem (self_mem_L _))⟩

theorem setA_not_mem_M {κ : Cardinal.{u}} {a : ZFSet.{u}} (ha : a ∈ setA) : a ∉ M κ := by
  rcases mem_pair.1 ha with rfl | rfl
  · exact zermelo_not_mem_M κ
  · exact fun h => zermelo_not_mem_M κ
      ((isClosedWorld_M κ).transitive.mem_trans (mem_singleton.2 rfl) h)

theorem setB_not_mem_L {b : ZFSet.{u}} (hb : b ∈ setB) : b ∉ L zermelo := by
  rcases mem_pair.1 hb with rfl | rfl
  · exact omega_not_mem_L_zermelo
  · exact fun h => omega_not_mem_L_zermelo
      ((isClosedWorld_L isTransitive_zermelo).transitive.mem_trans (mem_singleton.2 rfl) h)

theorem zermelo_mem_setA : (zermelo : ZFSet.{u}) ∈ setA := mem_pair.2 (Or.inl rfl)

theorem omega_mem_setB : (ω : Ordinal.{u}).toZFSet ∈ setB := mem_pair.2 (Or.inl rfl)

/-- **No element of the world contains an ordered pair `(a, b)` with `a ∈ A`
and `b ∈ B`**, in Kuratowski's encoding or in Badiou's. -/
theorem cross_not_mem {κ : Cardinal.{u}} {F a b : ZFSet.{u}} (hF : F ∈ world κ)
    (ha : a ∈ setA) (hb : b ∈ setB) : pair a b ∉ F ∧ bpair a b ∉ F := by
  have hm := isClosedWorld_world κ
  have hab := IsClosedWorld.pair_not_mem_union (isClosedWorld_L isTransitive_zermelo)
    (isClosedWorld_M κ) (setA_not_mem_M ha) (setB_not_mem_L hb)
  exact ⟨fun h => hab (hm.transitive.mem_trans (doubleton_mem_pair a b)
      (hm.transitive.mem_trans h hF)),
    fun h => hab (hm.transitive.mem_trans (doubleton_mem_bpair a b)
      (hm.transitive.mem_trans h hF))⟩

/-- **Lemmas 1 and 2 fail in a closed world of any uncountable strong limit
size.** For every strong limit cardinal `κ > ℵ₀` there is a world `m`, closed
under Badiou's three conditions (pp. 332–333), with exactly `κ` elements, and
two sets `A, B ∈ m` such that no element of `m` contains a pair `(a, b)` with
`a ∈ A`, `b ∈ B`. In particular the product `A × B` is not in `m`, and
neither is the graph of any function `A → B`, so of any relation between
objects `(A, α)` and `(B, β)`, whatever `α` and `β` are. -/
theorem exists_closedWorld_without_products {κ : Cardinal.{u}} (hκ : IsStrongLimit κ)
    (hω : ℵ₀ < κ) :
    ∃ m : ZFSet.{u}, IsClosedWorld m ∧ card m = κ ∧ ∃ A ∈ m, ∃ B ∈ m,
      (∃ a, a ∈ A) ∧ (∃ b, b ∈ B) ∧
      (∀ F ∈ m, ∀ a ∈ A, ∀ b ∈ B, pair a b ∉ F ∧ bpair a b ∉ F) ∧
      prod A B ∉ m ∧ ∀ f : A → B, graphSet f ∉ m := by
  refine ⟨world κ, isClosedWorld_world κ, card_world hκ hω, setA,
    mem_union.2 (Or.inl setA_mem_L), setB, mem_union.2 (Or.inr (setB_mem_M hω)),
    ⟨_, zermelo_mem_setA⟩, ⟨_, omega_mem_setB⟩, fun F hF a ha b hb => cross_not_mem hF ha hb,
    fun h => ?_, fun f h => ?_⟩
  · exact (cross_not_mem h zermelo_mem_setA omega_mem_setB).1
      (pair_mem_prod.2 ⟨zermelo_mem_setA, omega_mem_setB⟩)
  · let a : setA := ⟨zermelo, zermelo_mem_setA⟩
    exact (cross_not_mem h a.property (f a).property).1 (pair_mem_graphSet f a)

/-- **On Badiou's own definition of an inaccessible world** (an infinite strong
limit, dictionary p. 581): a closed world of Badiou-inaccessible cardinality
`ℶ_ω` without the product of two of its sets or the graph of any function
between them. -/
theorem badiouInaccessible_world_without_products :
    ∃ m : ZFSet.{u}, IsClosedWorld m ∧ Audit.IsBadiouInaccessible (card m) ∧ ∃ A ∈ m, ∃ B ∈ m,
      prod A B ∉ m ∧ ∀ f : A → B, graphSet f ∉ m := by
  have hκ : IsStrongLimit (ℶ_ (ω : Ordinal.{u})) :=
    isStrongLimit_beth.2 isSuccLimit_omega0.isSuccPrelimit
  have hω : ℵ₀ < ℶ_ (ω : Ordinal.{u}) := by
    rw [← beth_zero]
    exact beth_strictMono omega0_pos
  obtain ⟨m, hm, hcard, A, hA, B, hB, -, -, -, hprod, hgraph⟩ :=
    exists_closedWorld_without_products hκ hω
  exact ⟨m, hm, hcard ▸ ⟨hω.le, hκ⟩, A, hA, B, hB, hprod, hgraph⟩

/-- **On the standard definition**: if `κ` is inaccessible (uncountable,
regular, strong limit), there is a closed world of cardinality exactly `κ`
without the product of two of its sets or the graph of any function between
them. -/
theorem inaccessible_world_without_products {κ : Cardinal.{u}} (hκ : IsInaccessible κ) :
    ∃ m : ZFSet.{u}, IsClosedWorld m ∧ card m = κ ∧ ∃ A ∈ m, ∃ B ∈ m,
      prod A B ∉ m ∧ ∀ f : A → B, graphSet f ∉ m := by
  obtain ⟨m, hm, hcard, A, hA, B, hB, -, -, -, hprod, hgraph⟩ :=
    exists_closedWorld_without_products hκ.isStrongLimit hκ.aleph0_lt
  exact ⟨m, hm, hcard, A, hA, B, hB, hprod, hgraph⟩

/-! ### The objects and the relation -/

/-- The object on `X` in which every element inexists (`Id = ⊥`). -/
def nullApp (T : Type*) [Order.Frame T] (X : Type*) : Appearing T X where
  Id _ _ := ⊥
  symm _ _ := rfl
  trans _ _ _ := inf_le_left

/-- A nonempty null object satisfies the postulate: its only atom is `⊥`. -/
theorem nullApp_materialist {T : Type*} [Order.Frame T] {X : Type*} [Nonempty X] :
    (nullApp T X).Materialist := fun α hα =>
  ⟨Classical.arbitrary X, funext fun x =>
    le_bot_iff.1 ((le_of_eq (inf_idem (α x)).symm).trans (hα.ax2 x x))⟩

/-- Every function between null objects is a relation. -/
def nullRel {T : Type*} [Order.Frame T] {X Y : Type*} (f : X → Y) :
    Relation (nullApp T X) (nullApp T Y) where
  toFun := f
  map_E _ := rfl
  map_loc _ _ _ _ := funext fun _ => (bot_inf_eq _).symm

/-- **Lemma 2 fails.** In the world of `exists_closedWorld_without_products`,
for any transcendental `T`, there are objects `(A, α)` and `(B, β)` of the
world satisfying the postulate and a relation `ρ` between them whose graph
`F_ρ` is not in the world. (By `exists_closedWorld_without_products`, the
same holds for every relation between any objects on `A` and `B`.) -/
theorem graph_not_mem_world (T : Type*) [Order.Frame T] {κ : Cardinal.{u}}
    (hκ : IsStrongLimit κ) (hω : ℵ₀ < κ) :
    ∃ m : ZFSet.{u}, IsClosedWorld m ∧ card m = κ ∧ ∃ A ∈ m, ∃ B ∈ m,
      ∃ (WA : Appearing T A) (WB : Appearing T B) (ρ : Relation WA WB),
        WA.Materialist ∧ WB.Materialist ∧ graphSet ρ.toFun ∉ m := by
  have : Nonempty (setA : ZFSet.{u}) := ⟨⟨_, zermelo_mem_setA⟩⟩
  have : Nonempty (setB : ZFSet.{u}) := ⟨⟨_, omega_mem_setB⟩⟩
  refine ⟨world κ, isClosedWorld_world κ, card_world hκ hω, setA,
    mem_union.2 (Or.inl setA_mem_L), setB, mem_union.2 (Or.inr (setB_mem_M hω)),
    nullApp T _, nullApp T _, nullRel fun _ => ⟨_, omega_mem_setB⟩, nullApp_materialist,
    nullApp_materialist, fun h => ?_⟩
  let a : (setA : ZFSet.{u}) := ⟨zermelo, zermelo_mem_setA⟩
  let b : (setB : ZFSet.{u}) := ⟨_, omega_mem_setB⟩
  exact (cross_not_mem h a.property b.property).1
    (pair_mem_graphSet (nullRel (T := T) fun _ => b).toFun a)

end Exposure

end LogicsOfWorlds
