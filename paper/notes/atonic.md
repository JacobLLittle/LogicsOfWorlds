*Folded into paper.md, Section 13.3 (Finding 24) and 13.4 (2026-12-15).*

# Note for the editor: an explicit atonic world (Book VI)

File: `LogicsOfWorlds/BookVI/Atonic.lean`. Compiles with no `sorry`; the key
theorems use only the standard axioms (propext, Classical.choice, Quot.sound).

## What Badiou says

Book VI defines a world as **atonic** when its transcendental has no point:

> "A world is said to be atonic when its transcendental is devoid of points.
> The existence of atonic worlds is both formally demonstrable and
> empirically corroborated." (p. 420)

The appendix lists this as Statement 51: "There can exist worlds without
any point (atonic worlds)." The weight of the claim is political as well as
formal. Atonic worlds are where "democratic materialism" is at home:
"Without a point there's no truth, nothing but objects, nothing but bodies
and languages" (p. 420). A truth procedure needs points, so if atonic worlds
exist, there are worlds in which no truth can be produced.

The "formal demonstration" (Book VI, section 4, pp. 444–446) proves a
conditional: **if a classical transcendental has no isolate, it is atonic**.
An isolate is a degree `i ≠ µ` with nothing strictly between `µ` and `i`. In
lattice language it is an atom. This conditional is already formalized as
`atonic_of_no_isolate` (in `Points.lean`, with the missing step of ROADMAP finding 10
filled).

## What was missing

The conditional proves nothing about existence unless some classical
transcendental *has* no isolate. Badiou never gives one. His only classical
examples are finite Boolean algebras and power sets `P(E)`, and every one of
them has isolates (the singletons `{e}`). So these are never atonic: each
singleton is a point. The claim "atonic worlds formally exist" therefore
rested on an unexhibited object. This is not an error, since such algebras
are well known to set theorists, but it is a gap. It matters because the
book's account of "democratic materialism" depends on the claim.

## What is now proved

1. **Regular degrees form a classical transcendental** (`regularCBA`). In
   any transcendental `L`, the degrees `p` with `¬¬p = p` (the *regular*
   degrees) form a complete Boolean algebra. Its meet is the meet of `L`, and
   its envelope is `¬¬Σ`. This is the standard "double-negation" passage from
   an intuitionistic world to a classical one.

2. **The no-isolate criterion** (`regular_no_isolate`, `regular_atonic`).
   Suppose every nonzero degree of `L` contains two disjoint nonzero degrees,
   so every intensity of appearing can be split into two incompatible ones.
   Then the classical world of regular degrees has no isolates, and by
   Badiou's theorem it has no points. The proof: given a regular `a ≠ µ`,
   split it into disjoint `c`, `d`. Then `¬¬c` is regular, nonzero, at most
   `a`, and disjoint from `d`, so it lies strictly between `µ` and `a`.

3. **The tree** (`Tree`). Take finite yes/no histories (lists of booleans),
   with `x ≤ y` when `x` extends `y`. Take as degrees the sets of histories
   closed under extension (`LowerSet Tree`); this is a transcendental, in
   which the degree of an event is the set of histories in which it has
   become settled. Every history `x` continues in two incompatible ways,
   `x·0` and `x·1` (`ext_cons_disjoint`), so the splitting hypothesis holds
   (`Tree.split`).

4. **The atonic world** (`Tree.World`, `Tree.nontrivial`, `Tree.atonic`).
   The regular degrees of the tree form a classical transcendental with
   `M ≠ µ` and no points at all. This is the algebra of Cohen forcing, the
   tool of the independence proofs that Badiou himself uses in *Being and
   Event* (Meditations 33–36). It is pleasing that the formal witness of an
   atonic world is the same object that, in the earlier book, models the
   generic.

5. **The converse holds in classical worlds** (`atonic_iff_no_isolate`).
   Every isolate yields a point (`ofIsolate`), so a classical world is
   atonic exactly when it has no isolate. Badiou's sufficient condition is
   also necessary.

6. **"Neither atonic nor tensed"** (`neither_atonic_nor_tensed`). Badiou
   remarks that "many worlds are neither atonic nor tensed" (p. 423, the
   Brasília example). Formally this is easy: `P({0,1})` has points but, like
   every classical world (ROADMAP finding 11), is not tensed.

## A new observation: classicization destroys points

The tree's own transcendental (all lower sets, not only regular ones) is an
intuitionistic world, and it is **full of points**. Every history `x` gives
the point "is `x` among the histories where this is settled?"
(`Tree.historyPoint`). Distinct histories give distinct points
(`historyPoint_injective`), so there are infinitely many points.
`Tree.classicization_kills_points` states both facts together: the
intuitionistic tree world has infinitely many points, and its classical
shadow has none.

Philosophically, this sharpens Badiou's picture. Atony is not a property
that a world has on its own terms. Here it comes from a specific operation,
the passage to double negation: identifying each degree with the largest
degree that nothing incompatible with it can contradict. Each history is a
place where a decision ("yes or no at this step") has actually been made,
and the history points record exactly those decisions. The regular degrees
keep only what is stable under "not not", and in doing so they erase every
place where a decision was made. This matches Badiou's own description of
atonic worlds as worlds where "nothing happens" and "it is impossible to
decide anything" (p. 420). The formal mechanism is that classical
two-valuedness, imposed globally on a branching world, leaves no room for a
local yes/no.

## Suggested placement

In the Book VI section, right after the atonic theorem (Lemmas 2–4 and
Finding 10): one paragraph on the gap (no example given), one on the tree
construction, and one on classicization. ROADMAP records it as Finding 12
of the newer list.
