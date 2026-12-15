*Folded into paper.md, Section 10.5 (Remark R4 resolved; Finding 50), with edits to Sections 2.1, 2.2, 9.3, 10.2, 18, 19.1, 19.2 and Appendix A (2026-12-15).*

# Note for the editor: universal exposure and the closure of worlds

File: `LogicsOfWorlds/Exposure.lean`. It compiles with no `sorry`, and every
theorem below depends only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`; the two main theorems of Part 1 use only
`propext`).

This settles Section 19.1, item 3 ("The set-theoretic half of universal
exposure. Determine whether the graph `F_ρ` of a relation belongs to every
world satisfying Badiou's closure conditions, or whether binary union and
separation must be added", Remark R4). The answer is: it does not, binary
union (equivalently, pairing) must be added, and separation comes for free.
It also changes how the logical half should be described: universal
exposure, as Badiou defines it, is not just true but trivial.

Suggested place in the paper: Section 10.5 (Remark R4) and the "Universal
exposure is a theorem" bullet of Section 10.2, with the set-theoretic part
next to Section 9.3 on inaccessibility.

## 1. What Badiou says

**The concept.** In the conceptual exposition a relation between two
objects is "exposed" when a third object "composes a commutative triangular
diagram with the two initial objects" (p. 316); that object is an
*exponent*. The relation is "universally exposed" if, "given two distinct
expositions of the same relation, there exists between the two exponents one
and only one relation such that the diagram remains commutative" (p. 317).
"The definition of the logical completeness of a world can then be put very
simply: every relation is universally exposed" (p. 317).

He explains it with the "metaphor of the visible": a relation is universally
exposed when "there exists an object of this world from which the relation
in question is seen as closely as possible" (p. 318). For the relation
between the earth and the sun, "One may for example maintain that this
'universal' exponent is, in 'our' galaxy, the star Proxima Centauri"
(p. 318). Distance is the point: "I must be far enough away to 'see' the
totality of the relation without thereby leaving the world" (p. 319), so
that "The universal exposition of a relation is clearly an index of the
dimension of the world" (p. 319).

**The thesis.** "The connection between the dimension of a world and its
logical completeness is in fact entirely rigorous" (p. 320): "from the fact
that every world contains—in an ontological sense—an inaccessible infinity
of objects, it follows that every relation is universally exposed within it"
(p. 320). This is "the second fundamental thesis of materialism", and with
it "we can affirm here too the subordination of the main properties of
appearing to the deepest determinations of multiple-being" (p. 320). The
Quebec example ends: "the universality of the exposition depends entirely on
the resources of the world, on its objective density" (p. 321).

**The definitions.** The formal exposition makes this precise (p. 340). An
exponent of `ρ : (A, α) → (B, β)` is an object `(C, γ)` with relations
`f : C → A` and `g : C → B` such that `ρ ∘ f = g`. The relation is
universally exposed "if there exists an exponent (U, υ) of the relation ρ
such that, for every other exponent (C, γ) of the same relation, there
exists, from (C, γ) towards (U, υ), a single relation that commutes the
diagram", which "basically means that f ° k = l, and that g ° k = m"
(p. 340). Then: "from the fact that every world is ontologically closed (its
type of infinity is inaccessible) we deduce that it is logically complete
(every relation is universally exposed within it)" (p. 341).

**The proof.** The appendix (pp. 345–352) builds the graph
`F_ρ = {(a, ρ(a))}` with identity `α ∩ β` and shows it is a universal
exponent (Lemmas 3–6). To know that `F_ρ` is a set *of the world*, Lemma 1
puts the product `A × B` in the world:

> "If A and B are both in a world, they are, by virtue of the property of
> ontological closure of worlds, on an inaccessible infinite level of
> multiple-being. Such a level is closed for the fundamental operations of
> set theory, namely ∪ (union), P (set of parts), as well as the separation,
> within a set, of the elements of this set which have a given property"
> (p. 345)

and continues: "Consequently, there exists on this level the union A ∪ B,
the set constituted by all the elements of A and all the elements of B"
(p. 345). He encodes the ordered pair as `{a, {a, b}}`, separates "within the
set A ∪ (P(A ∪ B))" all the elements of that form, and leaves injectivity to
the reader: "I leave the demonstration of this point to the inquisitive
reader. It is very instructive" (p. 346). Lemma 2 then obtains `F_ρ` as a
subset of the product.

Two things to keep in view. The closure conditions of a world (pp. 332–333)
are transitivity, dissemination `∪A` ("the set of the elements of the
elements", p. 332) and totalization `P(A)`. The `∪` of Lemma 1 is first
named among these and then used as the *binary* union `A ∪ B`, which is a
different operation.

## 2. What is proved

### 2.1 The source is a universal exponent (`Relation.domain_isUniversalExposition`)

Take any relation `ρ : (A, α) → (B, β)`. The source itself, with `f = id`
and `g = ρ`, is an exponent, since `ρ ∘ id = ρ`. It is universal: if
`(C, l, m)` is another exponent, so `ρ ∘ l = m`, then `k = l` gives
`id ∘ k = l` and `ρ ∘ k = ρ ∘ l = m`; and it is the only choice, because
`id ∘ k = l` already says `k = l`.

In the language of category theory, Badiou's exponents are the cones over
the diagram that consists of the single arrow `ρ`, and a universal exponent
is a limit of that diagram. The limit of a single arrow is always its
source. Nothing about the world is used, not its size, not its other
objects, not even the postulate of materialism.

The Lean statement allows the exponents to range over any class of objects
(`ObjClass`: whatever a world counts as its objects) that contains `(A, α)`.
So `logicallyComplete` says: **every world is logically complete**, whatever
its objects and whatever its size. For Badiou's own objects (those satisfying
the postulate) this is `objects_logicallyComplete`.

### 2.2 Every universal exponent is the source (`IsUniversalExposition.exists_inverse`)

Limits are unique up to a unique isomorphism, and here that means: if
`(U, f, g)` is any universal exponent of `ρ`, then `f : U → A` has a
two-sided inverse relation `k : A → U`, with `g ∘ k = ρ`. Badiou's graph is
an instance. The map `a ↦ (a, ρ(a))` is a relation from `A` to the graph
(`Relation.toGraph`, no hypothesis needed), the first projection undoes it
and it undoes the first projection (`fst_comp_toGraph`, `toGraph_comp_fst`),
and under this isomorphism the second projection is `ρ` itself
(`snd_comp_toGraph`). The appendix's Lemmas 3–6 are correct, and restated in
the terms of p. 340 they say that the graph is a universal exposition
(`graph_isUniversalExposition`). What they construct is the source in
disguise: the graph's identity `α ∩ β` reduces to `α` by P.8 (`graph_Id`,
already in `Relation.lean`).

### 2.3 A charitable reading (`World.hasLimits`)

The appendix builds a product, and "complete" in category theory means that
every small diagram has a limit. Perhaps Badiou meant this stronger
property, of which the single arrow is only the first case. It holds as
well, and again for every world: a world, with relations taken up to atoms,
is equivalent to a category of sheaves (`World.equivSheaf`, Section 11), and
sheaf categories have all small limits. Products, equalizers and pullbacks
exist in every world, with no hypothesis on its size.

### 2.4 Separation is free, binary union is not

Back to sets. A world `m` is closed if it is transitive and contains `∪A`
and `P(A)` whenever it contains `A` (`IsClosedWorld`, `Worlds.lean`).
Separation needs no extra axiom: a subset of an element `X` of `m` is an
element of `P(X)`, which is in `m`, so by transitivity the subset is in `m`
(`IsClosedWorld.mem_of_subset`). Singletons are in `m` too, because `{a}` is
a subset of `P(a)` (`singleton_mem`).

Binary union is the problem. A closed world contains `A × B` for all of its
elements `A`, `B` exactly when it contains `{a, b}` for all of its elements
`a`, `b` (`Exposure.prod_closed_iff_pair_closed`). One direction: the pair
`(a, b)` of `{a} × {b}` contains `{a, b}`. The other: with pairs one gets
`A ∪ B = ∪{A, B}`, then `P(P(A ∪ B))`, and `A × B` is a subset of that. So
"Lemma 1" is equivalent to closure under pairs, which Badiou's three
conditions do not give, as the next construction shows.

### 2.5 A closed world without products (`Exposure.exists_closedWorld_without_products`)

**Theorem.** For every strong limit cardinal `κ > ℵ₀` there is a closed
world `m` with exactly `κ` elements and two sets `A, B ∈ m` such that no
element of `m` contains an ordered pair `(a, b)` with `a ∈ A` and `b ∈ B`,
whether pairs are Kuratowski's `{{a}, {a, b}}` or Badiou's `{a, {a, b}}`.
In particular `A × B ∉ m`, and the graph of every function from `A` to `B`
is not in `m`.

The construction joins two closed worlds that do not meet.

- For a transitive set `x`, let `L(x)` be the union of `x, P(x), P(P(x)),
  …` (`Exposure.L`). It is a closed world (`isClosedWorld_L`) and it is even
  closed under pairs (`pair_mem_L`).
- The first world is `L(Z)`, where `Z = {∅, {∅}, {{∅}}, …}` is the set of
  Zermelo's numerals (`zermelo`).
- The second is `M(κ)`, the union of the worlds `L(α)` over the ordinals
  `α < κ` (`Exposure.M`).
- The union of two closed worlds is closed (`IsClosedWorld.union`). But if
  `a` is in the first and not the second, and `b` in the second and not the
  first, then `{a, b}` is in neither (`pair_not_mem_union`), and neither is
  anything that has `{a, b}` inside it, such as the pair `(a, b)` or a set
  of such pairs.
- `A = {Z, {Z}}` and `B = {ω, {ω}}`. The elements of `A` are not in `M(κ)`,
  and the elements of `B` are not in `L(Z)`.

The two non-memberships come from one lemma (`chain_mem`). If
`z₀ ∈ z₁ ∈ z₂ ∈ ⋯` and `zₖ ∈ Pᵏ(x)`, then `z₀ ∈ x`, since each power-set
step can only be undone one membership at a time. The set `ω` contains the
chain `2 ∈ 3 ∈ 4 ∈ ⋯` of von Neumann numerals, so if `ω` were in some
`Pᵏ(Z)`, then `2 = {∅, {∅}}` would be a Zermelo numeral, and it is not: each
of those has at most one element. In the other direction `Z` contains the
chain `{{∅}} ∈ {{{∅}}} ∈ ⋯`, so if `Z` were in some `Pᵏ(α)`, then `{{∅}}`
would be an element of an ordinal, hence an ordinal, and it is not even a
transitive set.

The size is exactly `κ` (`card_world`). `L(Z)` has at most `κ` elements
because each `Pᵏ(Z)` is smaller than `κ` (`κ` is a strong limit). `M(κ)` has
at most `κ · κ = κ` elements, and at least `κ`: otherwise the initial
ordinal of `2^|M(κ)|`, which is below `κ` because `κ` is a strong limit,
would lie inside `M(κ)` and have more elements than `M(κ)` (Cantor).

**Both readings of "inaccessible".** On Badiou's own definition (an infinite
strong limit, dictionary p. 581; see Section 9.3), `ℶ_ω` qualifies, so there
is a Badiou-inaccessible closed world without products
(`badiouInaccessible_world_without_products`). On the standard definition,
if `κ` is an inaccessible cardinal (uncountable, regular, strong limit), the
theorem gives a closed world of cardinality exactly `κ` without products
(`inaccessible_world_without_products`). ZFC cannot prove that such `κ`
exist, so this is the strongest form available: the hypothesis cannot be
rescued by taking "inaccessible" in the textbook sense.

**The relation.** `graph_not_mem_world` puts objects on `A` and `B` and a
relation between them, for any transcendental `T`: the objects in which
every element inexists (`Id = ⊥`). They satisfy the postulate (their only
atom is the null one), and every function between them is a relation. Its
graph is not in the world. These objects are degenerate, but the theorem of
2.5 covers every object on `A` and `B` and every relation between them,
since it excludes the graph of every function.

The one Badiou-inaccessible size not covered is `ℵ₀`. There the only
nonempty closed world is `V_ω`, the hereditarily finite sets, which is closed
under pairs, so Lemma 1 holds. (This is a short argument from
`card_lt_of_mem` and foundation; it is not formalized.)

### 2.6 The repair (`graphSet_mem_of_pair_closed`, `bprod_mem_of_pair_closed`)

Add closure under pairs (equivalently, binary union) to the three
conditions, and everything in the appendix goes through: products, the graph
of every function between two sets of the world (a subset of the product),
and Badiou's own product `A ⋅ B` in his encoding, separated from the right
set (below).

### 2.7 Badiou's ordered pair (`bpair_inj`, `bpair_not_mem_badiouSet`)

The exercise checks out. If `{a, {a, b}} = {c, {c, d}}` then `a = c` and
`b = d` (`bpair_inj`). It is "instructive" because it needs foundation: the
cases `a = {c, d}` and `c = {a, b}` would give `a ∈ c ∈ a`.

The set from which Lemma 1 separates the pairs is wrong by one power set.
A pair `{a, {a, b}}` has elements `a ∈ A` and `{a, b} ∈ P(A ∪ B)`, so it is a
*subset* of `A ∪ P(A ∪ B)`, an element of `P(A ∪ P(A ∪ B))`
(`bpair_mem_powerset`), and in general not an element of `A ∪ P(A ∪ B)`.
Already for `A = B = {∅}`, the pair `{∅, {∅}}` is not
(`bpair_not_mem_badiouSet`). The slip is harmless once `P` is applied once
more.

## 3. What checks out and what does not

- **Correct:** the appendix's Lemmas 3–6 (the graph is an object, the
  projections are relations, every exponent factors uniquely through it);
  the injectivity of Badiou's pair; the claim that every relation is
  universally exposed.
- **Correct but trivial:** universal exposure itself. The universal exponent
  of a relation is its own source.
- **False as a derivation:** "from the fact that every world is
  ontologically closed ... we deduce that it is logically complete"
  (p. 341). Logical completeness holds in every world, of any size, and the
  "connection between the dimension of a world and its logical completeness"
  (p. 320) does not exist.
- **False:** Lemma 1, "if A and B appear in a world, their product also
  appears within it" (p. 346), for worlds closed under Badiou's conditions,
  on either reading of "inaccessible". Lemma 2 fails with it.
- **Slip:** Lemma 1 slides from dissemination `∪A` to binary union
  `A ∪ B`, and separates the pairs from `A ∪ P(A ∪ B)` instead of
  `P(A ∪ P(A ∪ B))`.

## 4. What it means

Badiou presents the second thesis of materialism as the global companion of
the first. The postulate of materialism ties each atom of appearing to an
element of being; the second thesis was to tie the completeness of a world's
logic to the size of its being, the "subordination of the main properties of
appearing to the deepest determinations of multiple-being" (p. 320). The
formalization undoes the second tie, in two ways.

First, on the side of logic, completeness costs nothing. In the metaphor of
the visible, the closest point from which the earth–sun relation can be
"seen", in Badiou's exact sense, is the earth itself: from the earth one sees
the earth by the identity and the sun by the relation, and every other
viewpoint that sees the relation, Proxima Centauri included, sees it through
the earth, in exactly one way. There is no need to be "far enough away"
(p. 319); the most distant observers are not privileged, and the
"overabundance" of a world (p. 321) plays no role. If one reads completeness
more ambitiously, as the existence of all limits, it still holds in every
world, because a world is a topos.

Second, on the side of being, the ontological closure that Badiou does
impose is too weak to deliver even the sets his proof uses. A world closed
under dissemination and totalization can contain two beings without
containing anything that pairs them. Such a world is not exotic: it is two
perfectly ordinary worlds placed side by side, and its size can be any
uncountable strong limit, including a genuinely inaccessible one. To make
the appendix work one must add pairing, an axiom about the *co-presence* of
beings in one world, not about the size of the world.

So the subordination runs, if anything, the other way. The logic of
appearing guarantees the universal exposure of every relation by itself; what
being must supply, if relations are to exist as sets of the world, is that
any two beings of a world can be counted together as one. That is a
requirement of unity, not of infinity: a modest one, but not the
inaccessibility he invokes.

## 5. Caveats

- The objects in Part 1 are Lean types with an `Appearing` structure, not
  elements of a set-theoretic world `m`. Part 1 therefore says nothing about
  membership in `m`; that is the subject of Part 2.
- Part 2 is about sets (`ZFSet`). It does not model the transcendental `T`
  and the identity functions as elements of `m`. They can be: with
  `T = {µ, M}` coded as `{∅, {∅}}`, `T` and the identity functions of the
  objects on `A` and on `B` lie in `m`, because each of the two halves of
  `m` is closed under pairs. Only what pairs the two halves is missing.
- Lemma 2 needs Lemma 1 only if a relation of the world is not itself
  assumed to be an element of `m`. Badiou's own proof proceeds that way. If
  one instead requires relations, as sets of pairs, to be elements of `m`,
  then Lemma 2 is immediate, and the counterexample shows something else:
  that world has no relations at all from `A` to `B`. Lemma 1 fails either
  way.
- The `ℵ₀` exception (Section 2.5) is argued, not formalized.
- The informal definition on p. 317 ("given two distinct expositions ...
  there exists between the two exponents one and only one relation") is
  ambiguous about direction. We formalize the precise definition of p. 340.

## 6. Suggested edits

- Section 10.2, bullet "Universal exposure is a theorem": add that it is
  trivial, since the source is a universal exponent and every universal
  exponent (the graph included) is isomorphic to it.
- Section 10.5 (Remark R4): replace "We have not formalized that
  set-theoretic half" with the result of Section 2.5 above, and the repair
  of Section 2.6.
- Section 9.3 or 10.5: the two readings of "inaccessible" both fail for
  Lemma 1 (`badiouInaccessible_world_without_products`,
  `inaccessible_world_without_products`).
- Section 19.1: item 3 is done.
- Section 19.2 ("relations are universally exposed"): perhaps "relations are
  universally exposed, trivially".
- Appendix A: rows for `Exposure.lean`.

Next free paper Finding number, as the editor said: 50. This is ROADMAP
Finding 43.
