*Folded into paper.md, Section 13.5, with pointers in Section 11.4 and Appendix A; page corrections applied (2026-12-15).*

# Note for the editor: Badiou's points are the points of the topos (Books III and VI)

File: `LogicsOfWorlds/ToposPoints.lean`, building on `FrameSite.lean` (the
site of territories), `BookVI/Points.lean`, `BookVI/Atonic.lean` and
`BookVI/Spatial.lean`. It compiles with no `sorry`, and every theorem below
depends only on Lean's three standard axioms.

Suggested place in the paper: the Book VI section (points), with a pointer
from Section 11 (the topos). It ties the two together.

## 1. What Badiou says

Book III ends with the claim that "a world, as a site of being-there, is a
Grothendieck topos" (p. 295); `paper/notes/topos.md` explains in what sense
this is now proved. Book VI then introduces the points of a world, with no
reference to that claim. A point is a decision:

> "it ultimately suffices to consider the surjective homomorphisms of T in
> the direction of T0, the transcendental {0, 1} of ontology. Such a
> function [...] exposes a complex world to an evaluation or a decision by
> 'yes' or 'no'." (p. 438)

> "We call 'point' of T a surjective homomorphism of T on T0." (p. 439)

Points are meant to give the world a shape: "Thus points rather naturally
provide something like the topological summary of the transcendental. They
space out the world." (p. 416). Some worlds have none: "An atonic world is a
world without any points." (p. 444)

**Page numbers.** By the printed page numbers of the PDF, the formal
definition of a point is on p. 439 (its lead-in is on p. 438) and the
"topological summary" sentence is on p. 416. The paper currently cites
pp. 438 and 415 for these two quotes.

## 2. The question

Topos theory has its own notion of a point. A point of a topos is a way of
viewing every object of the topos at a single "place", through its stalk
there; formally, a geometric morphism from the topos of sets. For a topos of
sheaves on a site, the points are given by the *fiber functors* of the site
(SGA 4, Exposé IV, 6.3), and Mathlib formalizes exactly this notion as
`GrothendieckTopology.Point`: a functor `Φ` from the site to sets whose
category of elements is cofiltered, and which turns every covering family
into a jointly surjective one.

So if a world is a topos, it has two candidate notions of point: Badiou's
(Book VI), defined directly on the transcendental, and the topos's own. Are
they the same? Badiou never asks.

## 3. What is proved

They are the same, and so is the notion of "enough points".

- `SitePoint.toPoint`: a point `Φ` of the site `(T, territories)` gives a
  Badiou point, which affirms a degree `p` exactly when the fiber `Φ(p)` is
  inhabited. That this is a surjective `∩`-`Σ` map uses exactly the two
  defining properties of a fiber functor: cofilteredness gives conjunction,
  and joint surjectivity on the territory `B` of `ΣB` gives the envelope.
- `SitePoint.ofPoint`: a Badiou point gives a point of the site, whose fiber
  over `p` is a one-element set if the point affirms `p` and empty
  otherwise.
- `SitePoint.toPoint_ofPoint`: there and back gives the same Badiou point.
- `SitePoint.fiber_subsingleton`, `SitePoint.ofPointToPointIso`: every fiber
  of a point of the site has at most one element (because `T` is an order),
  so every point of the site is isomorphic to the one its Badiou point gives
  back. Up to isomorphism, the points of the topos are exactly Badiou's
  points.
- `SitePoint.isEmpty_iff`: a world has points in Badiou's sense exactly when
  its topos has points.
- **`SitePoint.hasEnoughPoints_iff`**: the topos has enough points (Mathlib's
  `HasEnoughPoints`: a small family of points that jointly detects
  isomorphisms of sheaves, SGA 4 IV 6.5) exactly when Badiou's points
  "summarize" the world, that is, separate its degrees
  (`BookVI.EnoughPoints`, from `paper/notes/spatial.md`).
- Book VI's examples, transferred:
  - `Tree.site_isEmpty_point`, `Tree.world_not_hasEnoughPoints`: the
    explicit atonic world of `BookVI/Atonic.lean` is a Grothendieck topos
    with no points at all, in any universe.
  - `Tree.degrees_hasEnoughPoints`: the intuitionistic tree world, of which
    the atonic world is the classical shadow, gives a topos with enough
    points.
  - `chain_hasEnoughPoints`: every complete chain of degrees (such as
    `[0, 1]`) gives a topos with enough points.
  - `classical_hasEnoughPoints_iff`: a classical world gives a topos with
    enough points exactly when it is atomic.

## 4. What it means

**1. Book VI's points are forced by Book III's topos.** Badiou introduces
points as a new primitive, motivated by the image of decision. The theorem
shows that he had no freedom here: once a world is a topos, its points in
the sense of topos theory are exactly the surjective `∩`-`Σ` maps to
`{0, 1}`. The "decision by 'yes' or 'no'" (p. 438) that Book VI describes is
what topos theory calls looking at the world through a single stalk. The two
halves of the book's "topological" apparatus, sheaves (Book III) and points
(Book VI), turn out to be one structure seen twice.

**2. "Summarizing" the world is having enough points.** Badiou's image of
points as "the topological summary of the transcendental" (p. 416) is exact
precisely when the topos has enough points, which is the standard condition
under which the logic of a topos can be checked point by point, as in
ordinary topology. The results of `spatial.md` (atonic worlds summarize
nothing; chains and the tree world are summarized faithfully; a classical
world is summarized iff it is atomic) are therefore statements about toposes
in the usual sense.

**3. Atonic worlds are the textbook toposes without points.** The standard
example of a Grothendieck topos with no points is the topos of sheaves on an
atomless complete Boolean algebra. The repository's explicit atonic world is
such an algebra: the regular degrees of the binary tree, which is the
Boolean algebra used in Cohen forcing (`paper/notes/atonic.md`). There is an
irony here. Forcing is the mathematics of *Being and Event*, where it
models the generic procedure of a truth. In the terms of *Logics of
Worlds*, the world in which forcing takes place is atonic: it offers no
point to decide, so no body can treat a point in it (`BookVI/Bodies.lean`).
Yet the first of Badiou's conditions "for the existence of a subjectivizable
body" is that "the world must not be atonic" (p. 474). This is an
observation about the formal objects, not a claim Badiou makes.

## 5. Caveats

- Mathlib's `GrothendieckTopology.Point` is a point of the *site* (a fiber
  functor). That these are the points of the topos `Sh(T)` is SGA 4 IV 6.3;
  Mathlib uses it to define the stalk functor `Point.sheafFiber`, but the
  identification with geometric morphisms is not re-proved here.
- Points are taken with fibers in the same universe as `T`.
