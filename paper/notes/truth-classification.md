*Folded into paper.md, Section 14.5 (Findings 71–74), with edits to Sections 2.2, 13.2, 14.6, 19.1 and Appendix A (2026-12-15).*

# Note for the editor: which worlds admit a truth, the complete classification

File: `LogicsOfWorlds/BookI/TruthClassification.lean` (about 640 lines). It
compiles with no `sorry`, no new linter warning, and every theorem listed
below depends only on Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). The full build passes. One new Mathlib module is imported,
`Mathlib.Order.Irreducible`, for the standard notion of a prime element
(`InfPrime`).

This closes the last open case of Section 19.1, item 7 ("Which
transcendentals admit a truth?"), which still says: "Open: infinite worlds
that lack coatoms above every degree or enough points." It also turns the two
sentences of Section 14.5 marked "argued, not formalized" into theorems.

Numbering. ROADMAP findings 64 to 67 are the findings below. The paper's next
free finding number was 71 when I wrote this, so I propose paper Findings 71
to 74 for ROADMAP 64 to 67, in that order; please check `paper.md` before
numbering, because other threads add findings.

Suggested place in the paper: Section 14.5, right after the finite-worlds
paragraph of Finding 51, as a subsection "The complete answer"; one sentence
in the section on Book VI points (Section 13) for Finding 71; the edits listed
in Section 7 below.

## 1. What Badiou says

Book I ends its analysis of the body with five conditions "in an order of
decreasing generality" for a point to be treated, and the fifth is the one
that matters here: "The envelope of the efficacious part Cε must differ from
ε. This means that in the body Cε there is an organ for the point, and
therefore that this body treats that point" (p. 491). Where it fails, "there
are worlds in which the point is not treated. These are inorganic worlds"
(p. 491). He concludes that the system "imposes very rigorous criteria", so
that "the creation of a truth ... is rather rare" (p. 491), and yet:

> As rare as it may be, the effective treatment of a point by a body ... is by
> no means determined not to be. When it comes to the body that bears their
> subjective form, some truths are therefore always possible. (p. 491)

Book VI had already put the weight on this capacity: "it is the capacity to
treat the point that matters, what I have called the existence of an organ for
the point" (p. 433). And the Conclusion makes life depend on it: to live is to
be an element of the body of a subject, for a point that the body treats.

So the question has two halves. Which worlds make the fifth condition
satisfiable at all? And is Badiou's "always possible" true of them? Finding 34
(Boolean algebras and chains) and Finding 51 (coatoms) answered part of the
first half. This note answers all of it.

## 2. Where the question stood

Finding 51 gave the criterion `treatable_iff_coatom`: a point of Book VI is
treatable iff its non-maximal affirmations have a largest element, which is
then a coatom (a degree `s ≠ M` with nothing strictly between `s` and `M`). It
gave two obstructions that hold in every world (no coatom, or three coatoms),
two sources of truth (an isolated maximum, or two coatoms that cover), and an
exact answer, "an intermediate degree and at most two coatoms", under two
side conditions: every degree below `M` lies under a coatom (`IsCoatomic`),
and the points of the world separate its degrees (Book VI's "enough points").
Every finite world meets both conditions, and so does the topology of a `T₁`
space.

Outside those conditions the paper had only two remarks "argued, not
formalized": that `2 × 2 × B`, with `B` an atomless complete Boolean algebra,
has two coatoms and no truth, and that an atomless Boolean algebra with a new
maximum on top has one coatom and no truth. It also stated, again without
proof, that a world measured on finitely many independent finite scales admits
a truth iff it uses one scale with at least three steps or exactly two scales.

## 3. What is proved

### 3.1 Points are prime degrees (Finding 64)

A point in Book VI's sense (p. 438) is a map `φ : T → {0, 1}` that conserves
intersection and envelope and is onto `{0, 1}`. Badiou shows that `φ` is
determined by the envelope `ΣE₀` of the degrees it sends to `0` (p. 445; in
the library `Point.zeroEnv`, `Point.φ_iff`: `φ p = 1` iff `p ≰ ΣE₀`). The new
fact is that `ΣE₀` is exactly a **prime degree**: a degree `z ≠ M` such that
`p ∩ q ≤ z` only if `p ≤ z` or `q ≤ z`. Conversely every prime degree `z` gives
a point, "a degree is affirmed iff it is not below `z`", and the two
constructions are inverse:

* `infPrime_zeroEnv`: `ΣE₀` of any point is prime. If `p ∩ q ≤ ΣE₀` but
  neither `p` nor `q` is, the point affirms both, hence their intersection,
  which is below `ΣE₀`: contradiction.
* `pointOfPrime`: the point attached to a prime `z`. Conservation of the
  envelope is the trivial fact that a join lies below `z` iff every member
  does; conservation of intersection is primality; surjectivity needs
  `z ≠ M`.
* `pointEquivPrime : Point T ≃ {z // InfPrime z}`.
* `infPrime_of_isCoatom`: every coatom is prime. If `p` and `q` are both not
  below the coatom `s`, then `s ∪ p = M = s ∪ q`, so by distributivity
  `M = (s ∪ p) ∩ (s ∪ q) = s ∪ (p ∩ q)`, which equals `s` if `p ∩ q ≤ s`, and
  `s ≠ M`.

This is the usual identification, in locale theory, of the points of a frame
with its prime elements. We proved it directly for Badiou's definition, so it
needs no citation. Badiou does not state it. It is what makes the
classification short: a truth is a pair of a coatom and a prime degree.

### 3.2 The classification (Finding 65)

`admitsTruth_iff_pair`. A world admits a truth (some point is treatable) iff
there are a coatom `s` and a prime degree `z`, with `s ≰ z`, such that every
degree other than `M` lies under `z` or under `s`.

Proof. If a point is treatable, `treatable_iff_coatom` gives the coatom `s`
that it affirms, with every non-maximal affirmed degree under `s`. Take
`z = ΣE₀`. It is prime, `s ≰ z` because the point affirms `s`, and a degree
other than `M` is either affirmed, hence under `s`, or not affirmed, hence
under `ΣE₀` by definition of an envelope. Conversely the point attached to
`z` affirms `s`, and an affirmed degree is not under `z`, so if it is not `M`
it is under `s`; the criterion makes the point treatable.

`admitsTruth_iff`. **A world admits a truth iff one of two things holds.**

* **(A) An isolated maximum over a point** (`IsolatedTopOverPoint`). The
  degrees other than `M` have a greatest element `s` (the maximum is
  *isolated*: there is a last degree before it, and `s` is then automatically
  a coatom), and some prime degree lies strictly below `s`. Equivalently, the
  world of degrees under `s` has a point of its own. Put differently, the
  world is a world with a point, with a new maximum added on top.
* **(B) Two coatoms that cover** (`CoveredByTwoCoatoms`). There are two
  distinct coatoms `s` and `t` such that every degree other than `M` lies under
  `s` or under `t`.

Proof of the two cases. From the pair `(s, z)` of the previous theorem: if `z`
is itself a coatom, then `z ≠ s` (because `s ≰ z`) and the pair `(s, z)` is
(B). If `z` is not a coatom, then, since `z ≠ M`, some `q` lies strictly
between `z` and `M`; `q ≰ z`, so `q ≤ s`, so `z < s`; and then every degree
other than `M` is under `z` or `s`, hence under `s`: that is (A). Conversely,
(A) gives the pair `(s, z)` directly (an isolated maximum makes `s` a coatom),
and (B) gives the pair `(s, t)` because coatoms are prime and distinct coatoms
are incomparable.

No hypothesis is placed on the world. The theorems of Finding 51 are special
cases: `finite_truth_iff` (a finite world has a coatom under every degree and
enough points), `t1_truth_iff`, the Boolean theorem and the chain theorem of
Finding 34.

`life_possible_iff_classification`. In a strict post-evental world whose
inexistent attains maximal existence, someone lives iff the transcendental
satisfies (A) or (B). This is `life_possible_iff` of Finding 34 composed with
the classification.

### 3.3 Three degrees that exhaust the world (Finding 66)

`not_admitsTruth_of_three`. If three degrees other than `M` are such that any
two of them join to `M`, then the world admits no truth. In case (A) any two
degrees other than `M` lie under `s`, so their join does too. In case (B) each
of the three lies under `s` or under `t`, so two of them lie under the same
coatom and their join cannot be `M`. Three distinct coatoms are the special
case (distinct coatoms join to `M`), which is Finding 51's obstruction; but the
lemma also applies to worlds that have no coatoms where it matters.

### 3.4 Products of worlds, "two scales yes, three scales never" (Finding 66)

A world measured on independent scales is a product of transcendentals with
the coordinatewise order (Section 14.5's grid `Fin 3 × Fin 3` is the example).
Say a world has an **isolated maximum** if the degrees other than `M` have a
greatest element (`HasIsolatedTop`). Every finite non-trivial chain has one; a
product of two non-trivial worlds never does (`not_hasIsolatedTop_prod`: the
degrees `(M, µ)` and `(µ, M)` are not maximal and join to the maximum).

* `admitsTruth_prod_iff`. **A product of two non-trivial worlds admits a
  truth iff both factors have an isolated maximum.** If `c` and `d` are the
  greatest degrees other than `M` in the factors, then `(c, M)` and `(M, d)`
  are coatoms that cover everything below `(M, M)`: that is (B). Conversely
  (A) is impossible in a product, and in (B) the two coatoms must lie in
  different factors (the degree `(M, µ)` is under one of them and `(µ, M)`
  under one of them, and neither coatom contains both), which forces
  `s = (M, s₂)` and `t = (t₁, M)`, and then the covering property says exactly
  that `t₁` is the greatest degree below `M` in the first factor and `s₂` in the
  second (`isolated_of_cover`).
* `not_admitsTruth_pi`. **If three coordinates of a product are non-trivial,
  the product admits no truth**, whatever the other factors are and however
  they are indexed. The three degrees "everything at its maximum except
  coordinate `i`, which is at `µ`" join pairwise to `M`, so
  `not_admitsTruth_of_three` applies.

The paper's claim about "finitely many independent finite scales" is therefore
proved for two scales (any two non-trivial finite chains, `admitsTruth_prod_iff`
with `hasIsolatedTop_fin3`) and for three or more non-trivial scales
(`not_admitsTruth_pi`). Its other clause, one scale with at least three steps,
is `linear_treatable_iff` of Finding 34. What I did not formalize is the
bookkeeping that reduces "exactly two non-trivial scales among many trivial
ones" to the binary product, and I did not state the three clauses as a single
theorem about `Π i, Fin (n i)`. One-line checks: `admitsTruth_grid` (the grid
`Fin 3 × Fin 3` admits a truth, as `Grid.treatable` showed with an explicit
point), `admitsTruth_bool_prod` (the four-element algebra, Finding 34),
`not_admitsTruth_cube` (the cube `2 × 2 × 2`, `Powerset3.not_treatable`).

### 3.5 A new maximum on top (Finding 67)

Add a new element above the maximum of a world `L`. Mathlib has the complete
lattice (`WithTop L`) but not the frame; `withTop_inf_sSup_le` proves
distributivity, and `NewTop L` is the resulting world (a type synonym, so the
new instance cannot clash with others).

`admitsTruth_newTop_iff`. **The enlarged world admits a truth iff the old
world has a point.** The old maximum is the greatest degree below the new one,
so the enlarged world has an isolated maximum, its only coatom is the old
maximum (`eq_of_top_of_isCoatom`), and (B) is impossible. A prime degree below
the old maximum of the enlarged world is exactly a prime degree of `L`
(`NewTop.infPrime_of_iff`), and prime degrees are points. So (A) says that
`L` has a point.

Two consequences. First, a single new summit can rescue a world that admitted
no truth: the open regions of the real line admit none (Finding 51, `t1_truth_iff`),
but put a new maximal degree on top of them and a truth is possible, because
the line has points. This shows how much the answer is about the *top* of the
world and how little about its richness. Second, and this is the example the
paper needed: take the atonic world of `BookVI/Atonic.lean`, which has no
points (`BookVI.Tree.atonic`), and put a new maximum on top. The result admits
no truth (`not_admitsTruth_newTop_atonic`) although it has an intermediate
degree and exactly one coatom (see 3.6).

### 3.6 Why both side conditions of the old exact answer are needed (Finding 67)

The old theorem `truth_iff_of_enoughPoints` says: if the world is coatomic and
has enough points, a truth is possible iff there is an intermediate degree and
at most two coatoms. Both conditions on the right, "intermediate degree" and
"at most two coatoms", are always necessary (`exists_intermediate_of_treatable`,
`atMostTwoCoatoms_of_treatable`). The new examples show they are not
sufficient without the side conditions, one example for each:

* `2 × 2 × B`, with `B` any non-trivial world without a coatom, for instance
  the atonic complete Boolean algebra of `BookVI/Atonic.lean` (`B` has no
  coatom because it is Boolean and has no isolate, `isAtom_compl`). By
  `isCoatom_prod_iff` its coatoms are only `(1, 0, M)` and `(0, 1, M)`
  (`isCoatom_two_two`), so `AtMostTwoCoatoms` holds
  (`atMostTwoCoatoms_two_two`) and `(1, 0, M)` is an intermediate degree; but
  `(1, 1, µ)` lies under neither, so the world is **not coatomic**
  (`not_isCoatomic_two_two`), and it admits no truth
  (`not_admitsTruth_two_two`, by three scales: `(1, 0, M)`, `(0, 1, M)` and
  `(1, 1, µ)` join pairwise to `M`). Packaged as `necessary_not_sufficient`
  and `atonic_two_two`. The first side condition cannot be dropped.
* The atonic world with a new maximum. It has the intermediate degree `of M`
  and one coatom; it is coatomic (`NewTop.isCoatomic`); but its only prime
  degree is the old maximum (`newTop_atonic_prime`), so its only point affirms
  nothing but `M`, and the points do not separate the degrees
  (`not_enoughPoints_newTop_atonic`). It admits no truth. Packaged as
  `atonic_newTop`. The second side condition cannot be dropped.

## 4. Checks

* `lake build` passes (3508 jobs, no `sorry`, no new warning). Every theorem
  named in this note depends on `propext`, `Classical.choice` and `Quot.sound`
  only (checked with `#print axioms`).
* Consistency with the older results, all proved independently before this
  file: the grid (two coatoms that cover) and the four-element algebra come out
  of the product theorem; the cube comes out of the three-scales theorem;
  every finite chain with at least three elements has an isolated maximum with
  a point beneath it (a chain has all its non-maximal elements prime), which is
  `linear_treatable_iff`; Boolean algebras, where (A) always fails (an element
  other than `µ` and `M` and its complement both lie below `M` and join to it,
  and the two-element algebra has no prime degree below its one non-maximal
  degree) and (B) forces exactly two coatoms that cover, which is the
  four-element algebra.
* A small formal point: the definitions of (A) and (B) quantify over elements
  of the world only, so nothing in them depends on the postulate of
  materialism; the postulate enters only in the translation from "treats" to
  "treatable" (Finding 20 and following), unchanged.

## 5. What it means

**The question has a complete answer, and it is about the summit.** A world
admits a truth iff its maximum `M` has one of two shapes. Either there is a
last degree `s` before `M`, and below it a point (a world with a point and a
new maximum on top), or there are exactly two last degrees that between them
cover everything below `M`. These are two readings of the same pair, a coatom
and a prime degree, with the prime degree either below the coatom or itself a
second coatom. Everything else is excluded: no last degree (dense worlds, the
real interval, every atomless Boolean algebra), three or more rival last
degrees (three or more independent ways of being almost maximal), a last
degree with nothing but emptiness beneath it (the atonic world with a new
top), and two last degrees that do not exhaust the world (the third scale of
`2 × 2 × B`).

**Badiou's "always possible" is refined, not rescued.** The p. 491 argument
shows that the envelope of the efficacious part is not *forced* to be `M`,
"the possibility ... is thus real". Findings 34 and 51 already showed that this
is not enough. The classification says exactly when the possibility is real,
and the list above is short. In the worlds Badiou calls "rare" the creation of
a truth is not rare in some probabilistic sense but impossible, by the shape of
the top. The weaker sentence that survives is "some truths are possible in some
worlds" (`all_hold` in the library), and now we can say which.

**The summit is at most a Two, and the Two has two forms.** Section 14.5's
slogan was that the summit of a world is at most a Two. It can now be stated
without conditions: one last rung with a point under it, or two last rungs
that exhaust the world. Our gloss: the first is a world one-dimensional near
the top, the second a world with exactly two independent dimensions near the
top, each with a last step; the new results say that independence beyond two
dimensions and continuity near the top both destroy truths. The second part of
that sentence is ours; Badiou does not say it. His own remark that a point is
introduced "in the form of an alternative" (p. 399) is a different matter, and
we should not claim the Two is his.

**Why points are primes matters philosophically.** A point in Book VI is
Badiou's formal version of a decision, a "yes or no" on the degrees of
appearing (a place of decision, p. 491). The prime-degree form says what the
decision *is*: a threshold `z` such that the point says "yes" to a degree iff
the degree is not below the threshold, and the threshold must be unsplittable
(an intersection of two degrees can lie under it only if one of them does). A
truth then needs a second ingredient, a coatom `s`, the highest degree short
of full existence, that the decision affirms and that bounds everything the
decision affirms short of full existence. The classification says when such a
pair exists. The two ingredients are independent: pointless worlds have
coatoms but no threshold, and worlds with many thresholds can have too many
coatoms.

**Life.** Under the strict postulate, "someone lives in this world after an
event" is equivalent to (A) or (B) (`life_possible_iff_classification`). Finite
worlds, and the worlds of open regions of `T₁` spaces, decide the question by
counting coatoms, as before. The theory of Book I does not make life possible
in the large worlds (the line, the plane, the continuum, the atonic world) that
a reader of the Conclusion would naturally imagine; it makes it possible in
small, few-sided summits. This is a limitation of the theory as formalized, and
the paper should say so plainly.

**A topological reading, not formalized.** In the frame of open sets of a
space `X` the standard dictionary (checked by hand, not in Lean) gives: coatoms
are the complements of the *minimal* non-empty closed sets, and prime degrees
are the complements of the *irreducible* closed sets. So (A) says there is a
least non-empty closed set `F₀` and an irreducible closed set strictly larger
than it, and (B) says there are two distinct minimal closed sets such that
every non-empty closed set contains one of them. In a `T₁` space the minimal
closed sets are the points and `t1_truth_iff` reappears: (B) says the space has
exactly two points, and (A) fails.

## 6. Caveats

* The results concern **Book VI points**, which conserve envelopes, and
  **treatable** points. Under the strict postulate treating is treatable;
  without it, the split of Finding 58 applies (existence versus uniqueness).
  Book VII's weaker point-like maps do not satisfy the three-coatom obstruction.
* (A) says "some prime degree lies strictly below `s`", which is the same as
  "the sub-world of degrees under `s` has a point" because a prime of the
  sub-world is a prime of the whole world when the maximum is isolated (a
  meet with `M` changes nothing). I stated (A) with the prime degree to avoid
  building the sub-world as a type (Mathlib has no frame structure on
  `Set.Iic s` that we could find).
* `NewTop L` is `WithTop L` with a frame structure proved by hand. Mathlib has
  the complete lattice only; if Mathlib later adds the frame, the instance can
  be removed.
* The product theorem is for binary products; the many-factor statement is
  proved for "three non-trivial coordinates, anywhere in an indexed product".
  The combined statement about `Π i, Fin (n i)` (one factor with at least
  three elements, or exactly two non-trivial factors) is not a single theorem.
* The topological reading in Section 5 is not formalized.
* I did not use Veilahti or any outside source; everything here is a
  consequence of the definitions already in the library, and the page-cited
  quotations of Section 1 were checked against the text (pp. 433, 491).

## 7. Suggested edits for the paper

1. **Section 14.5, "All worlds" (Finding 51).** After the finite-worlds
   paragraph, add the subsection "The complete answer" with Findings 71 to 74
   (ROADMAP 64 to 67): points are prime degrees; the classification (A) or (B)
   with the two proofs sketched in 3.1 and 3.2; three degrees that exhaust the
   world; two scales yes, three never; a new maximum on top; the two infinite
   examples. Replace the sentence "Both assumptions are needed for infinite
   worlds (argued in the note, not formalized): ..." by the theorems
   `atonic_two_two` and `atonic_newTop` (with `not_isCoatomic_two_two` and
   `not_enoughPoints_newTop_atonic`). Replace "In general (argued, not
   formalized) a world measured on finitely many independent finite scales
   admits a truth iff ..." by `admitsTruth_prod_iff`, `not_admitsTruth_pi` and
   `linear_treatable_iff`, with the caveat of Section 6 above.
2. **Section 14.5, closing paragraph.** Replace "the summit of a world is at
   most a Two. A truth needs the region just below `M` to be a single degree,
   or two degrees whose union is `M`" by the exact statement (A) or (B), keeping
   the sentence that the parallel with p. 399 is the paper's gloss.
3. **Section 14.6 ("What is it to live?").** One sentence: someone lives in a
   strict post-evental world iff the transcendental satisfies (A) or (B)
   (`life_possible_iff_classification`).
4. **Section 13 (Book VI points).** One paragraph: points are the prime
   degrees (`pointEquivPrime`), `ΣE₀` is the prime of a point, and the
   atonic worlds are the frames without primes.
5. **Section 19.1, item 7.** Mark as done by Findings 51, 71 and 72, and drop
   "Open: infinite worlds that lack coatoms above every degree or enough
   points". The remaining residuals of the truth question: the topological
   reading in 5 (a statement about `Opens X`), and the single-theorem version
   for `Π i, Fin (n i)`.
6. **Section 2 (results tables) and Appendix A (text-to-Lean map).** One row
   for `BookI/TruthClassification.lean`: the page references are pp. 438–445
   (points), p. 491 (the five conditions), p. 508 (life).
7. **Section 17 (interpretive choices).** Nothing new: the classification
   uses Badiou's definition of a point and the library's `Treatable`, as
   Finding 51 does.
