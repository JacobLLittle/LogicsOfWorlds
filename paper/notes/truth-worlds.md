*Folded into paper.md, Section 14.5 (Finding 51), with edits to Sections 2.2, 14.6, 19.1 and Appendix A (2026-12-15).*

# Note for the editor: which worlds admit a truth

File: `LogicsOfWorlds/BookI/TruthWorlds.lean`. It compiles with no `sorry`,
and every theorem depends only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`; `treatable_of_isolated` uses only
`propext`). The full build passes.

This settles Section 19.1, item 7 ("Which transcendentals admit a truth?
Finding 34 answers this for Boolean algebras and chains. A characterization
for arbitrary frames would say exactly in which worlds anyone can 'live'"),
and the matching open item of Milestone 11 in `ROADMAP.md`. The answer has
three layers:

1. an exact criterion, valid for every frame and every point;
2. two obstructions, valid in every world: no coatom, or three coatoms;
3. complete answers for all finite worlds and for the topologies of `T₁`
   spaces.

Finding 34's two families (Boolean algebras, chains) become special cases.

Suggested place in the paper: Section 14.5, right after Finding 34, as a
paragraph or subsection "All worlds" with a new Finding 51; a one-sentence
correction in Section 14.6; item 7 of Section 19.1 marked done (details in
Section 7 below).

## 1. What Badiou says

A body treats a point only through an *organ*. The efficacious part of a
body `Cε` for a point `φ` is made of the elements of the body, other than
the trace, whose existence affirms the point; the organ is the envelope of
that part, "to the extent that it is distinct from ε", and "Only if it
possesses an organ for φ will we say that a body Cε treats the point φ"
(p. 488). If the envelope is the trace itself, the part is "dispersed or
inorganic" (p. 488). Book VI had already put the weight there: "it is the
capacity to treat the point that matters, what I have called the existence
of an organ for the point" (p. 433).

The fifth of the five conditions for a truth is this requirement, and
Badiou names its failure: "there are worlds in which the point is not
treated. These are inorganic worlds" (p. 491). He then argues that a
truth is always possible in principle. The elements of the efficacious part
"cannot have the maximal degree of existence. Accordingly, their envelope is
not forced to have the maximum value M", so "As rare as it may be, the
effective treatment of a point by a body ... is by no means determined not
to be", and "some truths are therefore always possible" (p. 491).

The Conclusion builds its answer to "What is it to live?" on this: "To live
is thus an incorporation into the present under the faithful form of a
subject" (p. 508). It ends with the promise that no human animal will
"encounter always and everywhere atonicity, the inefficiency of the body or
the dearth of organs capable of treating its points" (pp. 513–514).

## 2. Where the question stood

Section 14.5 showed that under the strict postulate, whether a point can be
treated depends only on the transcendental `T` and the point. It can be
treated exactly when it is *treatable* (`Treatable`, `treats_iff_of_strict`):

- some non-maximal degree affirms it, and
- the supremum of all the non-maximal degrees that affirm it is still
  below `M`.

Under the postulate every degree is realized in the body, so that supremum
is the envelope of the efficacious part: the second clause says the body
has an organ. Finding 34 computed the answer for two families. A complete
Boolean algebra has a treatable point iff it is the four-element algebra
(`boolean_treatable_iff`). A chain has one iff its maximum is isolated from
below (`linear_treatable_iff`). Every other transcendental was open.

## 3. What is proved

### 3.1 The criterion

**Theorem (`treatable_iff_coatom`).** A point `φ` (in Book VI's sense: a
map to `{0, 1}` that conserves conjunction and envelope) is treatable iff
there is a degree `s` such that

- `s` is a **coatom**: `s ≠ M`, and nothing lies strictly between `s` and
  `M`;
- `φ` affirms `s`;
- every non-maximal degree that affirms `φ` lies below `s`.

*Why.* Suppose `φ` is treatable, and let `s` be the supremum of its
non-maximal affirmations (the organ). A point conserves envelopes, so it
affirms `s`; thus `s` is the largest non-maximal degree that affirms `φ`.
If `b` is strictly above `s`, then `φ` affirms `b`, because points are
monotone. So `b` is either `M` or below `s`, and it cannot be below `s`.
Hence `b = M`, and `s` is a coatom. Conversely, if such an `s` exists, the
supremum of the non-maximal affirmations is at most `s`, which is below
`M`.

So under the postulate, **the organ of any body that treats a point sits
immediately under the maximum**: nothing lies between its degree of
existence and `M`. It is the largest degree that can affirm the point
without being everything.

### 3.2 Two obstructions, in every world

**No coatom, no truth** (`not_treatable_of_no_coatom`). If above every
non-maximal degree there is always another non-maximal degree, no point is
treatable. This covers the chains `ℕ ∪ {∞}` and `[0, 1]` of Finding 34. It
also covers every atomless Boolean algebra (a Boolean algebra has coatoms
exactly when it has atoms), and every world that is dense below its
maximum.

**Three coatoms, no truth** (`not_treatable_of_three_coatoms`). If `T`
has three distinct coatoms, no point is treatable. The argument is short.

1. Let `s` be the coatom of a treatable point `φ`, and let `d`, `e` be two
   distinct coatoms.
2. Then `d ∪ e = M`, since anything strictly above a coatom is `M`
   (`coatom_sup_eq_top`).
3. By distributivity, `s = s ∩ M = s ∩ (d ∪ e) = (s ∩ d) ∪ (s ∩ e)`.
4. `φ` affirms `s` and conserves unions, so it affirms `s ∩ d` or `s ∩ e`,
   and therefore `d` or `e`.
5. An affirmed coatom lies below `s`, and a coatom below the coatom `s` is
   `s` (`coatom_eq_of_affirmed`).

So of any two distinct coatoms, one is `s`, and three distinct coatoms
cannot all satisfy this. In such worlds nobody lives, and this needs only
the plain materialist postulate, not the strict one
(`nobody_lives_of_three_coatoms`, `nobody_lives_of_no_coatom`).

### 3.3 Two sources of truth

**An isolated maximum** (`treatable_of_isolated`). Suppose the non-maximal
degrees have a supremum below `M`. That supremum is then the only coatom,
and every degree below `M` lies under it. In such a world every point that
affirms some non-maximal degree is treatable. This is the general form of
the chain case.

**Two coatoms that cover** (`treatable_of_two_coatoms`). Suppose `s` and
`t` are coatoms and every degree below `M` lies under `s` or under `t`.
Then any point that affirms `s` and denies `t` is treatable.

### 3.4 The exact answer for finite worlds

**Theorem (`truth_iff_of_enoughPoints`).** Make two assumptions about a
world:

- every degree below `M` lies under some coatom;
- the world has enough points in Book VI's sense: distinct degrees are told
  apart by some point (`BookVI.EnoughPoints`).

Then some point is treatable iff both of the following hold:

- the world has a degree strictly between `µ` and `M`;
- it has at most two coatoms.

Every finite world satisfies both assumptions, so the theorem decides
every finite transcendental (`finite_truth_iff`). Combined with
`life_possible_iff`, it gives `finite_life_possible_iff`: in a finite world
obeying the strict postulate, someone lives iff the transcendental has an
intermediate degree and at most two coatoms.

The new ingredient is that finite worlds have enough points. More
generally, so does every world without infinite descending chains
(`exists_point_of_not_le`, `enoughPoints_of_wellFoundedLT`). Suppose `a`
is not below `b`. Take `j` minimal among the degrees that are below `a`
and not below `b`. Then "at least `j`" is a point:

- it conserves meets trivially;
- it conserves envelopes. If `j` is below the envelope of a family, then
  `j` is the envelope of its meets with the members. A meet strictly
  smaller than `j` is, by minimality, below `b`. If all the meets were
  strictly smaller, `j` itself would be below `b`. So some member is
  above `j`.

### 3.5 Topological worlds

The standard example of a frame is the set of open regions of a space,
ordered by inclusion. Each place `y` of the space gives a point of that
world: "the region contains `y`" (`placePoint`). Now suppose the space is
`T₁`: each single place is closed, as in every metric space and every
Hausdorff space. Then the complement of a place is an open region, and it
is a coatom (`isCoatom_coPlace`). Different places give different coatoms
(`coPlace_injective`). Hence:

**Theorem (`t1_truth_iff`).** The world of open regions of a `T₁` space
admits a truth iff the space has exactly two places.

With one place there is no intermediate degree. With three or more there
are three coatoms (`t1_no_truth`). With exactly two, the world is the
four-element Boolean algebra, the one classical world of Finding 34. None
of these worlds admits a truth: the line, the plane, any metric space with
three points, Cantor space. Yet every place in them is a point of the
world. The theorem covers all points, including any extra points of a
space that is not sober, because the obstruction is about coatoms, not
about which points exist.

### 3.6 A world beyond Finding 34

The grid `Fin 3 × Fin 3` measures appearing on two independent three-step
scales. Its degrees are pairs `(i, j)` with `i, j ∈ {0, 1, 2}`, ordered
coordinate by coordinate.

- It is neither Boolean nor a chain.
- Its maximum is not isolated: it is the union of the two coatoms `(1, 2)`
  and `(2, 1)`.
- Every degree below `(2, 2)` lies under one of the two coatoms.

So the point "the second scale is at its maximum" is treatable
(`Grid.treatable`), with organ of degree `(1, 2)`. By contrast, the cube
`P({0, 1, 2})` is three two-step scales. It has three coatoms, and
`Present.lean` already showed it has no truth (`Powerset3.not_treatable`).

The pattern generalizes (argued here, not formalized). A product of finite
chains has one coatom for each factor with more than one element. So a
world measured on finitely many independent finite scales admits a truth
iff it uses one scale with at least three steps, or exactly two scales.

## 4. Checks

- **Consistency with Finding 34.** In a Boolean algebra the coatoms are
  the complements of the atoms. The four-element algebra has two, `P({0,
  1, 2})` has three, and an atomless algebra has none. In a chain, a coatom
  exists iff `M` is isolated from below, and `treatable_of_isolated`
  re-derives the "if" half of `linear_treatable_iff`.
- **Hand checks of the finite theorem:**
  - Boolean `2^n`: a truth iff `n = 2`;
  - chains with at least three elements: a truth;
  - the grids `2 × 3` and `3 × 3`: a truth;
  - the five-element world `{µ, a, b, a ∪ b, M}`, with `a`, `b`
    incomparable: a truth, through the points "at least `a`" and "at least
    `b`".

  In the last world the organ `a ∪ b` is not itself the "at least" of any
  point. So the coatom of the criterion can be a pure synthesis, not the
  generator of the point it serves.
- **The assumptions of the general theorem cannot be dropped** (argued, not
  formalized).
  - *Coatoms above everything.* In `2 × 2 × B`, with `B` an atomless
    complete Boolean algebra, there are two coatoms and many intermediate
    degrees, but no truth: the degrees `(1, 1, c)` with `c < M` lie under
    neither coatom.
  - *Enough points.* Put a new maximum on top of an atomless Boolean
    algebra. The result has one coatom and no truth, because its only point
    is "is the degree maximal?".
- **Axioms.** The main theorems use only the standard axioms (checked with
  `#print axioms`). No `sorry`.

## 5. What it means

**The organ sits just under the maximum.** Badiou's p. 491 argument
pictured room below `M`: non-maximal parts whose envelope is "not forced"
to be maximal. The criterion says how much room there must be: exactly one
step. Whenever a body has an organ for a point, the organ's degree of
existence has nothing between it and the maximum. And every non-maximal
degree that affirms the point must already be gathered under that one
degree.

**The summit of a world is at most a Two.** A truth needs the region just
below `M` to be one of two shapes:

- a single degree (`M` isolated), or
- two degrees whose union is `M`.

With three or more ways of being almost maximal, or with none, truths are
impossible. Badiou introduces the point "in the form of an alternative"
(p. 399), a choice between two. The theorem says that a world can host a
truth only if its maximum is itself at most two-sided. The parallel is our
gloss, not Badiou's.

**Topological worlds.** Think of a world as a space of places, with degrees
as regions. Then the familiar spaces admit no truth at all: the line, the
plane, anything metric. The only `T₁` world with a truth is the world of two
places, which is Finding 34's four-element algebra again. Book VI treats
the points of a world as forming a space. When the transcendental is itself
a familiar space, the points are all there, but no body can treat any of
them.

**Dimension.** A world measured on one scale with at least three steps, or
on exactly two independent scales, can host truths. A world measured on
three or more cannot. The more independent ways a world has of appearing
almost maximally, the less room it leaves for an organ.

**For the Conclusion.** The promise that one will not meet "always and
everywhere ... the dearth of organs capable of treating its points" (pp.
513–514) is now a precise claim. Some of the worlds one inhabits must have
a maximum with at most two immediate predecessors, and the relevant degrees
must lie beneath them. For finite worlds under the strict postulate, the
question "can anyone live here?" is decided by counting coatoms.

## 6. Caveats

- **Treatability, not treatment.** The criterion is about treatability,
  which equals treatment under the strict postulate (as in Finding 34).
  Under the plain materialist postulate only the obstructions carry over:
  `nobody_lives_of_three_coatoms` and `nobody_lives_of_no_coatom` assume
  only `Materialist` and a maximally existing trace. The positive results
  need the strict postulate, as Finding 34's did.
- **Book VI points only.** The results concern Book VI points, which
  conserve envelopes. Book VII's weaker `PointLike` (monotone, affirms `M`)
  does not give the three-coatom obstruction. "At least `{0, 1}`" in
  `P({0, 1, 2})` is monotone and treatable in the weak sense. But it is not
  a point: it affirms `{0} ∪ {1}` without affirming either. Badiou's points
  are the Book VI ones, so the theorem applies to his notion.
- **Infinite worlds.** For infinite worlds that lack either assumption of
  Section 3.4, only the criterion (3.1) and the two obstructions (3.2)
  apply. The two examples in Section 4 show that the "at most two coatoms"
  answer can fail there.

## 7. Suggested edits for the paper

1. **Section 14.5**, after Finding 34: a paragraph or subsection "All
   worlds". It would give the criterion, the two obstructions, the finite
   and `T₁` answers, and the grid example, as new **Finding 51**: "Which
   worlds admit a truth: at most two degrees under the maximum."
2. **Section 14.5**, the sentence "What survives is the weaker statement
   that truths are possible *in some worlds* (`all_hold`)": add "and
   Finding 51 says exactly which".
3. **Section 14.6**, "What it means": "would have to be non-classical, with
   a maximum isolated from below" is slightly too strong, since the grid
   shows that two coatoms whose union is `M` also work. Suggested wording:
   "would have to be worlds whose maximum has at most two immediate
   predecessors (Finding 51); classical worlds qualify only in the
   four-element case".
4. **Section 19.1**, item 7: mark done (Finding 51).
5. **Appendix A**: add `BookI/TruthWorlds.lean`.
