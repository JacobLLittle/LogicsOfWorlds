*Folded into paper.md, Section 13.3 (Finding 25) and 13.4 (2026-12-15).*

# Note for the editor: do the points summarize a world? (Book VI)

File: `LogicsOfWorlds/BookVI/Spatial.lean`. It compiles with no `sorry`.

## What Badiou says

Book VI presents the points of a world as its topological summary:

> "Thus points rather naturally provide something like the topological
> summary of the transcendental. They space out the world." (p. 415)

> "every world may be considered as a topological space once it is thought
> in terms of the points that its transcendental imposes" (p. 414)

The formal half proves that the points carry a topology. The interior of a
set of points is the union of the positivations `Pp` that it contains
(already formalized as `Int`, A-int1–4, in `Points.lean`). Badiou also
stresses what makes a topology philosophically interesting:

> "A topological space is a multiplicity such that the predicate 'being in',
> in the sense of 'being there', is separate from the predicate 'being an
> element of'." (p. 441)

## The question Badiou leaves open

A "summary" can be faithful or lossy. The summary of a degree `p` is its
positivation `Pp`, the set of points that affirm `p`. If two different
degrees have the same positivation, the points cannot tell them apart, and
the topological space forgets part of the world. Locale theory calls a frame
whose points do separate all its elements a frame with *enough points* (a
spatial frame). Badiou never asks whether his worlds have enough points.

## What is now proved

- `enoughPoints_iff`: a world has enough points exactly when, for any
  degrees with `p ≰ q`, some point affirms `p` and denies `q`.
- `not_enoughPoints_of_atonic`: a nontrivial atonic world is summarized by
  nothing. Its points cannot even tell `M` from `µ`. This holds in particular
  for the explicit atonic world of `Atonic.lean` (`Tree.world_not_enoughPoints`).
- `chain_enoughPoints`: every complete chain of degrees has enough points
  (the threshold points).
- `Tree.degrees_enoughPoints`: the intuitionistic tree world has enough
  points (its histories). So classicization turns a perfectly summarized
  world into one summarized by nothing.
- **Classical worlds.**
  - `enoughPoints_iff_atomic`: a classical world has enough points iff every
    nonzero degree lies above an isolate.
  - `pos_surjective`: every set of points is a positivation.
  - `classical_Int_eq`: hence **the point space of every classical world is
    discrete**. `Int(A) = A` for every set `A` of points.
  - `classicalRepr`: a classical world with enough points is order-isomorphic
    to the power set of its points.
  - `powerset_enoughPoints`: Badiou's example `P(E)` has enough points.

## Why it matters for the reading of Badiou

1. **In classical worlds the topology is trivial.** Badiou presents the
   space of points as what separates "being there" from "being an element".
   In a classical world, though, every set of points is its own interior, so
   "being in A" and "belonging to A" coincide. The topological reading of
   appearing has content only in non-classical worlds. This fits Badiou's
   own remark (Book II, on classical worlds) that ontology, the
   mathematics of pure being, is itself a classical world: where logic is
   classical, being-there adds no topological depth to being. By contrast,
   in the intuitionistic tree world the distinction is real
   (`Tree.Int_singleton_root`, `Tree.not_discrete`). A single history is
   never an interior point of its own singleton, because any degree that
   holds at a history also holds at all of its continuations.

2. **The only classical worlds that points summarize are power sets.** So
   Badiou's choice of `P(E)` as his example is no accident. It is the
   universal case: a classical world is either a power set (atomic, and then
   exactly `P(points)`), or its points lose information. In the extreme, an
   atonic world loses everything.

3. **Spatial versus tensed.** Badiou measures how "pointed" a world is by
   counting: a tensed world has as many points as degrees (p. 446). Finding
   11 showed that no classical world is tensed, not even `P(E)`. "Enough
   points" is the better measure of the same intuition, that every
   difference in the world can be put to the test of a decision. Under it,
   `P(E)` and complete chains qualify, and atonic worlds fail completely.

## Suggested placement

Book VI section, after the topology of points (A-int1–4) and the atonic
world note. ROADMAP records this as Finding 13.
