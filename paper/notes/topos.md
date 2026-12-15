*Folded into paper.md, Sections 2, 11 and 18 (2026-12-15).*

*Addendum folded into paper.md, Sections 10.2, 11.2 and 11.4 (2026-12-15). Originally: new material on Badiou's note on p. 548 (`IndexedTopos.lean`): the p. 548 part of Section 3.5, point 7 of Section 4, and the last two bullets of Section 6. ROADMAP finding 24.*

# Note for the editor: "a world is a Grothendieck topos", proved (Book III scholium, p. 295)

Files: `LogicsOfWorlds/FrameSite.lean`, `LogicsOfWorlds/WorldTopos.lean` and
`LogicsOfWorlds/IndexedTopos.lean` (Badiou's note on p. 548), building on
`Sheaf.lean`, `Repair.lean`, `Completion.lean`, `Topos.lean`, `Strict.lean`
and `Audit.lean`. Everything compiles with no `sorry`, and every main theorem
depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Suggested place in the paper: Section 11.3 (whose last paragraph still says
the Mathlib packaging "is in progress") and Section 11.4; one line in the
table of Section 2.1; and one new row in the table of Section 2.2 (see the
end of this note).

## 1. What Badiou says

The scholium on the transcendental functor ends with the book's most
ambitious mathematical claim. After proving the "complete form of the
onto-logy of worlds" (the gluing theorem), Badiou writes:

> "Mathematicians, those unconscious ontologists, will say that the
> transcendental functor FA is a 'sheaf'." (p. 295)

> "Therefore, considering the world as a whole, we have the category of all
> the sheaves that go from the transcendental T towards all the objects of
> type (A, Id), which are there in this world. [...] This structure is called
> the 'Grothendieck topos'. A world, as a site of being-there, is a
> Grothendieck topos." (p. 295)

The claim is announced in the Preface, which places the whole book "under
the condition of the Grothendieck-event (or of Eilenberg, or Mac Lane, or
Lawvere. . .) and of the logical theory of sheaves" (p. 38), and it is
recalled at the start of Book V: "ontological synthesis, in the retroaction
on being of its transcendental localization, lets itself be thought as a
sheaf" (p. 389). The notes say where the mathematics comes from. Badiou asks
for "accessible expositions of the theory of complete Ω-sets" (p. 538),
sends the reader to "the comprehensive theory (complete Ω-sets and their
relations)" in Goldblatt's *Topoi* and to Sections 2.8–2.9 of Borceux's
*Handbook*, volume 3 (p. 538), and names the founding article: Fourman and
Scott, "Sheaves and Logic", 1979 (p. 539). The idea of the Grothendieck topos
and of the sheaf, he says, "shine in the sky of pure thought, like Sirius or
Aldebaran" (p. 540).

Three ingredients of the gluing theorem matter here.

- **Territories.** "We call territory of p, and write as Θ, every subset of
  T of which p is the envelope, that is p = ΣΘ." (p. 294; first introduced
  in Book II, as p. 291 recalls). A territory is "that whose global
  appearing p is capable of measuring synthetically" (p. 291).
- **Atoms.** A function `α : A → T` is an atom when it satisfies
  Ax. α.1, `α(x) ∩ Id(x, y) ≤ α(y)` (p. 248), and Ax. α.2,
  `α(x) ∩ α(y) ≤ Id(x, y)` (p. 249). The atom is *real* when "there exists a
  single a ∈ A such that for every x ∈ A we have α(x) = a(x) = Id(a, x)"
  (p. 250).
- **The postulate of materialism**: every atom is real (p. 250). But the
  very next page warns: "It does not follow from this that two
  ontologically different elements a and b prescribe different atoms. 'Atom'
  is a concept of objectivity, hence of appearing, and its laws of
  difference are not the same as those of ontological difference." (p. 251)

The purpose of the whole construction, in Badiou's words, is that "the
functor thereby guarantees the intelligibility of reascending from the
transcendental synthesis in appearing back to the real synthesis in
multiple-being" (p. 289).

**What the claim requires.** A *Grothendieck topos* is a category that is
equivalent to the category of sheaves of sets on a small *site*, that is, a
small category equipped with a Grothendieck topology, which says which
families of arrows count as *covers* (SGA 4, Exposé IV; Mac Lane and
Moerdijk, *Sheaves in Geometry and Logic*, ch. III). So p. 295 bundles three
claims: (a) there is a site, presumably built from `T`; (b) each object
gives a sheaf on it, by a functor (the "transcendental functor"); (c) the
category of the world's objects is equivalent to the category of all
sheaves on that site.

## 2. Where things stood before this note

- **Finding 11** (`Topos.lean`, `no_initial_object`): the category Badiou
  defines, with his objects and his relations (p. 337) as arrows, has no
  initial object, for any transcendental. Every topos has one, so the claim
  is false as stated.
- **Finding 2**: the "transcendental functor" `F_A(p) = {x | Ex = p}` is not
  even a presheaf, because localization is only defined up to atoms.
- **Finding 8** (`Sheaf.lean`): the atoms of extent `p` do form a sheaf, for
  every `T`-set, with or without the postulate.
- `Repair.lean`: relations induce morphisms of atom sheaves, and up to atoms
  this is full, faithful and functorial; `Completion.lean` (from another
  thread): every sheaf on `T` comes from a materialist object.
- The fidelity audit (`paper/notes/audit.md`, §2.2) pointed out that p. 295
  speaks of a category of *sheaves*, not of objects and relations, and
  recommended treating Finding 11 as a warning about a tempting reading
  rather than as a refutation. It also found Badiou's note on p. 548, quoted
  in Section 3.5 below.

All of this was proved in elementary form. What was missing was the
statement itself: an actual equivalence of categories with an actual
category of sheaves on an actual site, in Mathlib's sense, and a precise
answer to "which category is Badiou talking about?".

## 3. What is now proved

### 3.1 The site: Badiou's territories are the canonical topology

`FrameSite.lean` turns `T` into a site. The transcendental becomes a
category whose arrows `q ⟶ p` are the inequalities `q ≤ p`. A *sieve* on
`p` (a set of degrees below `p`, closed downward) **covers** `p` when the
envelope of its members is `p`, that is, exactly when its members form a
territory of `p`:

- `frameTopology T`: this topology, with the three axioms of a Grothendieck
  topology (maximality, stability under pullback, transitivity) checked.
- `mem_frameTopology`: a sieve covers `p` exactly when `p` is the envelope
  of its members; `generate_mem_frameTopology`: in particular, every
  territory of `p` generates a covering sieve. So covers are territories.
- **`frameTopology_eq_canonical`**: this topology *is* Mathlib's canonical
  topology on `T`, `Sheaf.canonicalTopology T`, the largest topology for
  which every representable presheaf is a sheaf.

The last result matters for the reading of "site of being-there". A frame
carries many Grothendieck topologies, and one might think that Badiou's
choice of territories as the covers is a choice. It is not. The territories
are the canonical topology, the one the transcendental carries by itself,
determined by its order alone. So the word "site" in "a world, as a site of
being-there" can be taken in the technical sense of SGA 4, and the site is
canonical: the transcendental with its territories.

### 3.2 The functor: an object goes to its sheaf of atoms

- `Appearing.atomSheaf W`: the atoms of extent `p` of an object `(A, Id)`,
  as an object of Mathlib's category `Sheaf (frameTopology T) (Type u)`.
  Restriction is localization (`α ↦ α ∩ q`); gluing is the pointwise
  envelope `x ↦ Σ_i α_i(x)`. No postulate is needed (Finding 8).
- `World.toSheaf`: the repaired transcendental functor. On objects it is
  `atomSheaf`; a relation `ρ : A → B` is sent to the morphism of sheaves
  "send the atom of `a` to the atom of `ρ(a)`" (`Relation.sheafHom`).
  It preserves identities and composition (`sheafHom_idRel`,
  `sheafHom_comp`).

This replaces Badiou's `F_A`, which sends `p` to the elements of existence
`p` and is not a presheaf (Finding 2), by the sheaf of atoms, which is. The
postulate is then exactly what makes this replacement lossless: it says that
every section of the atom sheaf comes from an element (`Sheaf.lean`,
`materialist_iff_sections`).

### 3.3 The category: the world taken up to atoms, and the equivalence

- `World T`: the objects of a world over `T`. An object is a set `A`, a
  function of appearing `Id : A × A → T` satisfying Badiou's axioms, and a
  proof of the postulate of materialism.
- `World.category`: the arrows are Badiou's relations (p. 337), **with two
  relations identified when they agree up to atoms** (`Relation.Equiv`: for
  every `a`, `ρ(a)` and `ρ'(a)` prescribe the same atom, that is, they
  appear absolutely identical in the world).
- **`World.equivSheaf : World T ≌ Sheaf (frameTopology T) (Type u)`**:
  the functor `World.toSheaf` is an equivalence of categories. Its three
  parts:
  - *faithful* (`Relation.equiv_of_sheafHom_eq`): two relations giving the
    same sheaf morphism agree up to atoms;
  - *full* (`Relation.exists_sheafHom_eq`): every morphism of atom sheaves
    comes from a relation (built in `Repair.lean` by choosing, for each
    element, an element that prescribes the image atom, which the postulate
    of the target provides);
  - *essentially surjective* (`World.ofSheaf`, `World.ofSheafIso`): every
    sheaf on `T` is isomorphic to the atom sheaf of an object. The object is
    the one of `Completion.lean`: its elements are all the local sections
    `(p, s)` of the sheaf, and the identity of two sections is the largest
    degree on which they agree.
- **`world_isGrothendieckTopos`**: `World T` is a Grothendieck topos.
- **`world_equiv_canonical`**: the site is `T` with its canonical topology.

The definition of Grothendieck topos used is `IsGrothendieckTopos E`: there
is a small category `C` and a Grothendieck topology `J` on it with
`E ≌ Sheaf J (Type u)`. This is the standard definition; Mathlib has sites
and sheaves but no name for the predicate, so the file defines it in two
lines and checks it on the obvious example (sheaves on `Prop`).

Two consequences are drawn in Lean, as illustrations that the topos
structure is really there:

- `World.isInitialPt`: the world has an initial object, the one-element
  object whose only element does not exist (`Ex = µ`). This is exactly what
  Finding 11 showed to be missing from Badiou's category; it reappears once
  relations are taken up to atoms.
- `World.hasSubobjectClassifier`: the world has a subobject classifier (an
  object of truth values), transported along the equivalence from Mathlib's
  theorem that sheaf categories have one.

### 3.4 The completion object is strict

- `FrameSheaf.strict`: the object built from a sheaf satisfies even the
  *strict* postulate (`Strict.lean`): each atom is prescribed by **exactly
  one** element. Two sections that prescribe the same atom have the same
  degree and the same restrictions, hence are equal.

So the objects that "realize" sheaves can always be chosen without
duplicates. This is what makes the next result possible.

### 3.5 Which category does p. 295 talk about? Four readings, four verdicts

The sentence on p. 295 can be read in four ways, and each is now settled by
a theorem. Reading A is the sentence's own wording, which the fidelity audit
argues is the right one. Readings B1 to B3 take the category to consist of
Badiou's objects with his Book IV relations as arrows. That is how the paper
has read it so far (Section 11.1), and how one naturally reads it once
Book IV supplies arrows between objects.

| Reading of p. 295 | Objects | Arrows | Verdict | Lean |
|---|---|---|---|---|
| A. The sentence's own wording: "the category of all the sheaves ... towards all the objects" | the atom sheaves of objects | all sheaf morphisms | **A topos**: it is all of `Sh(T)` | `atomSheaves_isGrothendieckTopos` |
| B1. Objects and relations, postulate as existence (as p. 251 requires) | materialist `T`-sets | relations, as functions | **Not a topos**, for any `T` | `LitWorld.not_isGrothendieckTopos` |
| B2. Objects and relations, postulate as uniqueness (the "single a" of p. 250) | strictly materialist `T`-sets | relations, as functions | **A topos** | `StrictWorld.isGrothendieckTopos` |
| B3. Objects and relations up to atoms (either reading) | materialist `T`-sets | relations up to atoms | **A topos**, equivalent to sheaves on `T` | `world_isGrothendieckTopos`, `world_equiv_canonical` |

**Reading A: the text's wording.** Badiou's sentence speaks of a category
whose objects are *sheaves*: "the category of all the sheaves that go from
the transcendental T towards all the objects of type (A, Id)". Since `F_A`
itself is not a sheaf (Finding 2), take for each object its sheaf of atoms.
`AtomSheaves T` is the category of these sheaves with all morphisms of
sheaves between them (a full subcategory of `Sh(T)`). By essential
surjectivity every sheaf on `T` is isomorphic to one of them, so the
inclusion is an equivalence and the category is a topos. On this reading
the sentence is true as written, but only after the repair of the scholium
(Finding 8): the sheaves have to be sheaves of atoms, not of elements. This
turns the audit's argument, which combined the elementary results of
`Repair.lean` and `Completion.lean`, into a single theorem about Mathlib's
sheaves.

**Reading B1: objects and relations, as defined.** `LitWorld T` is the
category of Badiou's objects with his relations as arrows, exactly as
defined. If it were equivalent to a category of sheaves, it would inherit an
initial object (sheaf categories have all colimits), and `no_initial_object`
says it has none. So for every transcendental this category is not a
Grothendieck topos. This is Finding 11, now as a theorem about the
predicate itself. In line with the audit, it is best read as a warning: the
category of objects with relations counted as plain functions is not the
topos.

**Reading B2: the strict postulate.** `StrictWorld T` has as objects the
`T`-sets in which every atom is prescribed by exactly one element, and as
arrows the relations themselves, with no identification. Here "appear
identical" and "are identical" coincide (`strict_injective`), so taking
relations up to atoms changes nothing; and by `FrameSheaf.strict` every
sheaf is still realized inside this category. So `StrictWorld T ≌ Sh(T)`,
and objects with relations do form a topos.

This is precisely the classical theorem Badiou cites. In Fourman and Scott's
theory, Badiou's atoms are called *singletons* (Ax. α.1 and α.2 are their
two axioms), and an `Ω`-set is *complete* when every singleton is
represented by exactly one element (Alvim, Mariano and Mendes, 2023,
arXiv:2302.03691, call this "Scott-completeness"). The strict postulate is
completeness, word for word. The central theorem of "the theory of complete
Ω-sets" that Badiou recommends on p. 538 is Fourman and Scott's: complete
`Ω`-sets form a category equivalent to sheaves on `Ω`.
`StrictWorld.isGrothendieckTopos` is that theorem, proved for Badiou's own
definitions, with his relations as arrows.

**Reading B3: up to atoms.** Keep the postulate as existence, as p. 251
insists, and identify relations that agree up to atoms. Then the category is
a topos, and `World.toSheaf` is an equivalence between it and the category
of reading A.

**Badiou's own note on p. 548.** In the notes, discussing an objection about
the postulate, Badiou writes:

> "The more arcane aspects of this affair involve the existence of an
> isomorphism between the universe (the topos, in effect) of sets indexed
> with no regard for the postulate of materialism and the universe (the
> topos) of the sets indexed with the postulate of materialism." (p. 548)

Here Badiou himself calls the universe of objects "the topos", and states
the Fourman–Scott fact that imposing the postulate does not change the
topos. The "tactic" is his reply to the objection: the Kronecker indexing of
a pure set `A` (identity is equality) is not materialist, because nothing
prescribes the null atom, so he replaces `A` by its "canonical classical
exposition" `A* = {∅} ∪ {{x} | x ∈ A}` (pp. 546–547). The audit checked that
the objection and the reply are both right (`Audit.Kronecker`).
`IndexedTopos.lean` now proves the note itself:

- `IndexedSet T`: sets indexed on `T` with no regard for the postulate. Its
  arrows are morphisms of atom sheaves. (Book IV relations cannot serve as
  arrows here, since P.8 needs the postulate; for `Ω`-sets, morphisms of
  atom sheaves amount to Fourman and Scott's functional relations.)
- `IndexedSet.equivSheaf`, `IndexedSet.isGrothendieckTopos`: this universe
  is the topos of sheaves on `T`.
- **`World.equivIndexed : World T ≌ IndexedSet T`**: forgetting the
  postulate is an equivalence of categories. This is Badiou's
  "isomorphism", in the right sense: the two universes do not have the same
  objects, but every indexed set is isomorphic, in the topos, to a
  materialist one, and the arrows match.
- `IndexedSet.withInexistentIso`: adding one inexistent element to *any*
  indexed set yields an isomorphic object of the topos.
- `IndexedSet.star_eq_withInexistent` and `IndexedSet.kroneckerIso`:
  Badiou's tactic is exactly such an addition. `A*` is `A` plus one
  inexistent (`∅`), so the Kronecker `A`, which fails the postulate, and
  `A*`, which satisfies even its strict form (`kronecker_star`), are
  isomorphic in the topos. That is precisely why the tactic is "the clue to
  this isomorphism": it changes the presentation of the object, not the
  object.

## 4. What it means

**1. On its own wording, Badiou's claim is right, and the mathematics
behind it is exactly the mathematics he cites.** The topos claim is not a
loose analogy. Read as the text states it, as a category of sheaves, it is
true once the sheaves are sheaves of atoms. Read as a claim about objects
and relations, it is the Fourman–Scott theorem, with the postulate of
materialism as its completeness hypothesis, and it fails only in the
identity of the arrows: with relations counted as plain functions, and the
postulate read as p. 251 demands, the category has no initial object.

**2. For objects and relations, the text is inconsistent at exactly the
point that decides the question.** Finding 4 noted that p. 250 defines real
atoms with "a single a ∈ A", while p. 251 says two different elements may
prescribe the same atom. The topos question shows what is at stake in that
wording. With "single" (the strict reading, the one that matches the theory
of complete `Ω`-sets Badiou cites), objects with relations form a topos.
With p. 251's correction (the existence reading, the one Badiou's
philosophy of appearing requires), they do not. Badiou cannot have both a
topos of objects and relations and the freedom of two beings to appear as
one, unless he takes arrows up to atoms or, as p. 295 literally does, passes
to the sheaves.

**3. The repair uses Badiou's own principle.** The identification that
restores the topos is "two relations are the same arrow when they send each
element to elements that appear identical". That is Badiou's own maxim on
p. 251: "'Atom' is a concept of objectivity, hence of appearing, and its
laws of difference are not the same as those of ontological difference." The
category that is a topos is the one whose arrows are individuated by
appearing rather than by being. In the language of Section 16 of the paper,
the topos is the place where "appear identical" legitimately becomes "are
identical": either by fiat (the strict postulate) or by quotient (the world
up to atoms).

**4. The site is canonical.** Badiou's territories (p. 294) are not one
choice among many: they are the canonical Grothendieck topology of the
transcendental. The "site of being-there" is the transcendental itself,
with the covers it determines by its own order.

**5. Retroaction, in a stronger form than Badiou claims.** Badiou wants the
functor to guarantee "reascending from the transcendental synthesis in
appearing back to the real synthesis in multiple-being" (p. 289). The
equivalence gives more than that. Not only can each object's appearing be
traced back to its elements; *every* coherent structure of appearing (every
sheaf on `T`) is the appearing of some object, and that object can be chosen
to satisfy the strict postulate. There is no way for a world to "appear"
coherently without there being a multiple of which it is the appearing.
The price is that the topos sees beings only up to isomorphism: it cannot
tell an object from the object obtained by merging elements that appear
identical. What the topos knows of a world is its appearing.

**6. The world's empty object is an inexistent, not the empty set.** The
initial object of the world up to atoms is the object with one element that
does not exist (`World.isInitialPt`). The empty set is not an object at all
(it fails the postulate: nothing prescribes the null atom). So in the topos
that a world is, "nothing" is represented by a single inexistent, which
fits Book IV's thesis that every object has a proper inexistent, and which
corresponds, under the equivalence, to the initial sheaf (one section over
`µ`, none elsewhere).

**7. The postulate is invisible to the topos.** By `World.equivIndexed`,
imposing the postulate of materialism changes nothing at the level of the
topos: every indexed set already has a materialist representative, obtained
by adding the elements that its atoms call for (in the Kronecker case, a
single inexistent). Badiou says as much on p. 548. So the postulate is not a
restriction on what can appear in a world. It is a requirement on how a
world's objects are presented: every atom of appearing must be carried by an
element. Precisely, being materialist is not invariant under isomorphism in
the topos: the Kronecker `A` and `A*` are isomorphic there, and only one of
them satisfies the postulate (`kroneckerIso`, `kronecker_star`). So the
postulate is a thesis about the being behind appearing, which the structure
of appearing alone cannot detect.

**8. What topos theory adds (standard facts, not formalized here).** Since a
world up to atoms is the topos of sheaves on the frame `T`:

- its subobject classifier is the sheaf `p ↦ {q ∈ T | q ≤ p}`: the world's
  object of truth values is its transcendental, appearing as an object, and
  the internal logic of the topos is the logic of `T`. This is the precise
  sense in which the transcendental is "the logic" of a world;
- the points of the topos (geometric morphisms from `Set`) correspond to
  the points of the frame, that is, to Book VI's points (frame
  homomorphisms `T → {0, 1}`); and the topos has enough points exactly when
  `T` does (see `paper/notes/spatial.md`);
- hence Badiou's atonic worlds (Book VI, `BookVI/Atonic.lean`) are toposes
  without points. The textbook example of a Grothendieck topos with no
  points is sheaves on an atomless complete Boolean algebra, and the
  repository's explicit atonic world, the regular degrees of the binary tree,
  is exactly such an algebra.

These connections are standard topos theory (Mac Lane and Moerdijk, ch. III
and IX) and would be natural next formalizations; they are not proved in
Lean here.

## 5. Caveats

- The equivalence is proved with `T`, the carriers of objects and the sheaf
  values all in the same universe, as is standard for Grothendieck toposes
  over a small site.
- `IsGrothendieckTopos` is defined in this repository, since Mathlib has no
  such predicate. It is the textbook definition, and nothing about the
  proofs depends on how it is phrased beyond "equivalent to sheaves on a
  small site".
- Objects are not quotiented: the twins of Section 3 are an object of
  `World T`, isomorphic there to the two-element object obtained by merging
  the twins into one element. Only arrows are identified.

## 6. Suggested additions to the paper

- **Section 2.1 table**, new row: "Book III Scholium | The category of the
  sheaves of atoms of a world's objects is the category of all sheaves on
  `T` with its canonical topology (whose covers are Badiou's territories),
  hence a Grothendieck topos; so is the category of objects and relations,
  up to atoms, or literally under the strict postulate | p. 295".
- **Section 2.2 table, Finding 11**: this note agrees with the audit's
  reclassification and gives it a precise form: true on the text's wording
  (reading A); for objects with relations, false as functions under p. 251's
  postulate (B1), true under p. 250's "single" (B2) and up to atoms (B3).
  The B1/B2 split is decided by the inconsistency of pp. 250–251
  (Finding 4). ROADMAP lists this as finding 23.
- **Section 11.1**: the "most natural precise reading" (objects and
  relations) should become reading B, after reading A.
- **Section 11.3**: replace "packaging it as a Mathlib
  `CategoryTheory.Equivalence` ... is in progress" by the equivalence
  `World.equivSheaf` and the four-readings table above.
- **Section 11.4**: points 1, 2, 3, 5, 6 and 7 above, and the p. 548 note
  with `World.equivIndexed` and `IndexedSet.kroneckerIso`.
- **Section 2.1 table**, second new row: "Notes, Book III | Badiou's
  'isomorphism' between the topos of sets indexed with and without the
  postulate of materialism holds, as an equivalence of categories; his
  Kronecker tactic is an isomorphism in that topos | pp. 546–548".
