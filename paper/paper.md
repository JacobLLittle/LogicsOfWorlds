# Checking the Greater Logic: a machine-verified reading of Badiou's *Logics of Worlds*

*Working paper, maintained alongside the Lean formalization in this
repository. Page numbers refer to Alain Badiou, *Logics of Worlds: Being and
Event II*, trans. Alberto Toscano (London: Continuum, 2009). Names in
`code font` are Lean definitions and theorems in this repository; Appendix A
maps each passage of the book to the file that checks it.*

---

## Abstract

*Logics of Worlds* (2006) contains, alongside its philosophy, a body of
mathematics: definitions, axioms and step-by-step proofs about how beings
appear in a world. We translated that mathematics into the Lean 4 proof
assistant, following Badiou's own definitions rather than textbook ones, and
asked of every proof whether it goes through. Most of it does. The theory of
the transcendental (Book II), atomic logic and the fundamental theorem of
real synthesis (Book III), the theory of relations and universal exposure
(Book IV), the theory of points (Book VI) and most of the formal theory of
the body (Book VII) are correct, and the formal skeleton of Book V becomes
a small consistent theory once the event is read as a passage between two
states of a world.

The failures are not scattered. Almost every substantive error traces to a
single slide that Badiou himself warns against: treating two beings that
*appear* identical in a world as if they *were* identical. Under his own
definitions two distinct elements can prescribe the same atom of appearing.
Each time he then speaks of "the" element, "a single" element or "the"
proper inexistent, the claim fails, and Lean produces a small, explicit
counterexample. This one slide falsifies the uniqueness clause of the
"complete form of the onto-logy of worlds" (p. 294), the uniqueness of the
proper inexistent (pp. 324, 342), the necessity of destruction after an
event (p. 395), formula 8 of the theory of the body (p. 487) and the
well-definedness of the organ (p. 488). It also makes the obvious reading
of "A world … is a Grothendieck topos" (p. 295) false, although Badiou's own
wording, once his sheaf is repaired, is true. Separately, his example of a
"tensed" world (p. 447) has fewer points than degrees, and his claim that
every world is "inaccessible" (p. 334) is false even on his own definition
of the word: his proof covers only the elements of a world, and a closed
world can be larger than all of its elements by more than one power-set
step.

The formal theory of the subject (Book I) is exact as a notation, and its
semantics is revealing. Negating the evental trace has content only before
the event, and under the postulate of materialism, which points a body can
treat is decided by the world's transcendental alone, so the body plays no
formal role in what a subject can do. The same holds for Badiou's "five
conditions" for a truth (p. 491). They are five independent conditions in
the order he gives, but his claim that "some truths are … always possible"
(p. 491) is false: a classical world admits a truth only if it has exactly
four degrees, and a linear world only if its maximum is isolated from
below. In every other such world, nobody "lives" in the sense of his
Conclusion.

Every one of these failures can be repaired, and the repairs are
informative. Working with atoms instead of elements turns the object into a
sheaf without any appeal to materialism, and shows that the postulate of
materialism is exactly a *completeness* axiom: it does no work in the logic
of appearing and one precise job in the synthesis of being. The paper
explains Badiou's text in detail, with his own words, then states what the
machine confirms, what it refutes and why, and what follows philosophically.

A final part checks the mathematics of the first volume, *Being and Event*
(1988). Badiou's thesis that "mathematics is ontology" is, by his own
account, not a mathematical statement, but every ontological claim he backs
with set theory can be checked, and almost all of them hold. The errors are
local: a characterization of natural multiples that runs in one direction
only, a missing non-emptiness clause in the theory of the generic, and a
statement of Easton's theorem that understates how undecided the size of
the state is, and misstatements in the theory of forcing. The fundamental
law of the subject and the independence of the continuum hypothesis are
theorems. One philosophical claim fails: a truth *can* change what is
veridical in a situation, as Badiou's own account of disqualification
requires. The confusion between appearing identical and being
identical that runs through *Logics of Worlds* has no counterpart there,
because in pure set theory identity is extensional.

---

## How to read this paper

Part I sets the scene: what Badiou is trying to do, why his mathematics can
be checked by machine, and a short guide to the few mathematical ideas the
rest of the paper uses. Readers who know the book can skip to the results
table in Section 2.

Part II goes through the book in Badiou's order. Each section has the same
four parts:

- **What Badiou says**, with his definitions and claims in his own words;
- **What the formalization confirms**;
- **What fails, and why**, with each counterexample explained in plain
  terms;
- **What it means**, philosophically.

Part III draws the threads together: the recurring problem of "appear
identical" versus "are identical", the interpretive choices on which the
findings depend, the philosophical implications, and what remains open.

Part IV checks the mathematics of the first volume, *Being and Event*, on
which the Greater Logic rests. Its page numbers refer to that book.

Two kinds of result are reported, and they are labelled differently.

- **Findings** (numbered 1–74; 35–39 and 41–47 concern *Being and Event*)
  are machine-checked. A Lean file states the
  claim or its negation and proves it.
- **Remarks** (R1, R2, …) come from close reading of the text. They point to
  places where Badiou's wording or citations go wrong, and are not themselves
  theorems. Where a remark is supported by a Lean result, the result is
  named.

The finding numbers are stable identifiers used throughout the repository.
They follow the order in which the results were obtained, not the order of
the book, so they appear out of sequence below. (`ROADMAP.md` keeps a
shorter running list with its own numbering; this paper's numbers are the
ones to cite.)

---

# Part I. Orientation

## 1. Introduction

### 1.1 Badiou's project

Alain Badiou's *Being and Event* (1988) made a provocative identification:
ontology, the science of being as such, *is* mathematics, specifically
axiomatic set theory. *Logics of Worlds* (2006), its sequel, takes up what
the first book left aside. Beings do not only *are*; they *appear*, always in
some particular situation, which Badiou now calls a *world*. A demonstration
in a Paris square, a painting by Hubert Robert, the battle of Gaugamela, the
Paris Commune: each is a world, and in each the same beings can appear more
or less intensely, and more or less identical to one another.

The book opens with a diagnosis of the present. Its dominant belief, which
Badiou calls *democratic materialism*, is condensed in a single statement:

> "There are only bodies and languages." (p. 1)

Against it he sets the *materialist dialectic*, which keeps the statement
and adds an exception:

> "There are only bodies and languages, except that there are truths."
> (p. 4)

The whole book is an attempt to make that "except that" rigorous: to say
what a world is, how a body can appear in it, how a world can change, and how
a truth can be built inside a world out of ordinary material. Badiou is
explicit that the analysis of appearing is the means and the theory of truths
and subjects the end: "I subordinate the logic of appearing, objects and
worlds to the trans-worldly affirmation of subjects faithful to a truth"
(p. 37).

### 1.2 Why there is something to check

The central thesis of the book is that appearing has a logic in the strict,
mathematical sense:

> "just as being qua being is thought by mathematics (a position that is
> argued for throughout *Being and Event*), so appearing, or
> being-there-in-a-world, is thought by logic." (pp. 37–38)

Badiou calls this logic the *Greater Logic* (Books II–IV) and places it
under the sign of modern category theory and sheaf theory. Just as the first
book was written "under the condition of the Cantor-event", this one puts
the relation between the transcendental and the empirical "under the
condition of the Grothendieck-event (or of Eilenberg, or Mac Lane, or
Lawvere. . .) and of the logical theory of sheaves" (p. 38).

This is not a loose analogy. From Book II on, every topic is presented
twice, "conceptually (meaning without any formalism and, each time, with
examples) and formally (with symbolisms and, if necessary, schemata and
calculus)" (p. 41). The formal expositions contain definitions, axioms, named
propositions (P.0 to P.11) and line-by-line proofs with a justification for
each step. Badiou is also clear about what kind of vigilance the formal parts
demand:

> "Let us say that ontology requires a deeper comprehension of formalisms,
> while the Greater Logic requires a more vigilant tracking of
> consecutions." (p. 39)

A "consecution" is a step from one line to the next. Tracking consecutions
is exactly what a proof assistant does. That makes the Greater Logic, and the
formal parts of Books V–VII that build on it, an unusually good candidate for
mechanical checking: the claims are precise enough to be true or false, and
the proofs are written out in enough detail to be followed step by step.

### 1.3 What we did

We translated Badiou's definitions into Lean 4, a proof assistant in which a
proof is accepted only if every step follows by the rules of logic from
earlier steps, and used the Mathlib library for standard mathematics
(lattices, sets, cardinals, topology). Then we asked of each proposition
whether it follows from the definitions as Badiou states them.

Three rules governed the translation.

1. **Follow Badiou, not a textbook.** Where his definitions differ from the
   standard ones, we formalize his. Otherwise we could not tell whether a
   gap is his or ours. When his definition turns out to coincide with a
   standard notion, we prove the coincidence instead of assuming it.
2. **Mark every judgment call.** Where his text admits more than one
   reading, the Lean source says so in a comment marked **NOTE**, and
   Section 17 of this paper lists every such choice and which findings
   depend on it.
3. **When a claim fails, find the smallest counterexample and then the
   repair.** A refutation is more useful when it shows *why* the claim
   fails, and when it comes with the nearest true statement.

### 1.4 What a machine check does and does not establish

A Lean file that compiles with no `sorry` (Lean's placeholder for a missing
proof) is a complete proof of every theorem in it. The command
`#print axioms` lists the logical axioms a theorem uses; for every result
here these are only Lean's standard ones (propositional extensionality,
quotients and choice). So when this paper says a statement is "proved" or
"refuted", there is no gap left for a human to fill.

What the machine cannot check is whether the Lean definitions capture what
Badiou meant. That is a matter of reading, and it is where disagreement is
legitimate. For that reason every definition cites the page it comes from,
the interpretive choices are collected in Section 17, and for the most
consequential choice (how to read "real atom") *both* readings are
formalized, so that the reader can see exactly what each one costs.

We also ran a separate fidelity audit (`Audit.lean`). It reread every core
definition against the text, looked for readings Badiou would reject, and
formalized the strongest alternative where there was one. The definitions
held up, but the audit changed the status of four findings. Badiou's own
definition of "inaccessible" is not the textbook one, which withdrew the
original counterexample and led to a subtler one that does refute his
claim (Finding 7). His topos claim is about sheaves, not about the
relations of Book IV, which makes it true on his wording (Finding 11). And
two supposed gaps turn out to be covered by his text (Findings 10 and 13).
This paper reports the findings as the audit left them.

## 2. Results at a glance

### 2.1 What checks out

Most of Badiou's mathematics is correct, and much of it is correct exactly
as he writes it. The following are machine-checked theorems, in most cases
following his own proof.

| Part | Result | Where |
|------|--------|-------|
| Book II | The transcendental's axioms are exactly those of a *frame* (complete Heyting algebra); reverse and dependence are Heyting negation and implication; the three characterizations of a classical world are equivalent; in the topos of a world, the object of truth values is the transcendental, "and", "or", "implies", "not" and "there exists" are Badiou's operations (taken within existence), and classical worlds are exactly the Boolean toposes | pp. 153–190 |
| Book III | P.1–P.7, including the fundamental theorem of atomic logic (P.7, real synthesis) | pp. 243–276 |
| Scholium | Existence of the gluing element in the "complete form of the onto-logy of worlds"; Badiou's coherence condition is exactly the sheaf matching condition | pp. 289–295 |
| Scholium | "A world … is a Grothendieck topos": the sheaves of atoms of a world's objects are all the sheaves on `T`, whose canonical topology has Badiou's territories as covers; objects and relations form a topos up to atoms, or literally under the strict postulate (the Fourman–Scott theorem) | pp. 294–295, 538, 548 |
| Book III, Scholium | `Id(a, b)` is the truth value of `a = b` in the world's topos, for every `T`-set; `a = a` is `Ea`, existence is definable as `∃y (y = a)`, the law of identity `∀x (x = x)` is `M` though reflexivity fails, and Ax. α.1 holds for every formula (Section 11.8) | pp. 243–259 |
| Book IV, Scholium | Relations between objects are exactly, up to atoms, the total functional predicates of the world's many-sorted logic; the converse direction is one use of the postulate on the target (Section 11.9) | pp. 301, 327–342 |
| Notes | Badiou's "isomorphism" between the universes of sets indexed with and without the postulate of materialism holds, as an equivalence of categories; his Kronecker tactic is an isomorphism in that topos | pp. 546–548 |
| Book IV | Every element of a world is smaller than the world; every world is infinite; P.8–P.10; every relation is universally exposed (the "second constitutive thesis of materialism"), trivially and in every world, whatever its size; every world has all small limits | pp. 331–352 |
| Book V | Every line of the Table of the forms of change; the absolutization of the inexistent; destruction under a unique inexistent | pp. 390–396 |
| Book VI | Points are the frame homomorphisms to `{0, 1}`; positivations form a topology; a classical world is atonic exactly when it has no isolate, and atonic worlds exist; in an atonic world no body treats a point | pp. 420, 438–447, 474 |
| Book VII | Formulas 1–7 of the theory of the body; every organ is immanent to its region of efficacy | pp. 483–489 |
| Book I | Every structural claim about the three mathemes (what lies above and below their bars, the destinations, the order production → denial → occultation); incorporation is the production of consequences | pp. 45–63 |

### 2.2 What does not, and why

The findings are grouped by kind. The last column names the source of each
error; "amphiboly" means the slide from "appear identical" to "are identical"
analysed in Section 16.

| # | Finding | Pages | Kind | Source |
|---|---------|-------|------|--------|
| 1 | The "complete form of the onto-logy of worlds" claims a *unique* gluing element. It is unique only up to prescribing the same atom; a three-element counterexample is machine-checked. | 294 | False statement | Amphiboly |
| 7 | "Every world is measured by an inaccessible cardinal" is false even in Badiou's own sense of the word (p. 581: an infinite strong limit). A closed world `H` has all its elements below `ℶ_ω` but `ℶ_ω < |H| ≤ 2^ℶ_ω`, so it is reached from `ℶ_ω` by one power set. His proof covers only elements. (The earlier witness `V_(ω+ω)` meets his definition and is withdrawn.) | 333–335, 575, 581 | False statement | Elements vs. the whole |
| 9 | "The" proper inexistent is not unique; Lemma 4 of the Book IV appendix infers uniqueness from "appear identical". | 324, 342, 349 | False statement | Amphiboly |
| 15 | An event need not destroy anything: with two inexistents there is an event with no death. | 379, 395 | False statement | Amphiboly |
| 17 | Formula 8 of the theory of the body is false; its proof uses antisymmetry of `<` on elements. | 486–487 | False statement | Amphiboly |
| 23 | Badiou's example of a tensed world, `P(E)`, has fewer points than degrees; no transcendental has as many isolates as degrees. Every infinite complete chain, such as `[0, 1]`, is tensed. | 422, 446–447 | False example | Cantor's theorem |
| 29 | Under the postulate, which points a body treats is fixed by the transcendental; two strict post-evental bodies over the same world have the same present, contradicting the growing body of p. 52. (Refined by Finding 61: under existence alone the body contributes one bit, whether the trace has a clone, which can only remove points.) | 52, 490–491 | False statement | Postulate saturates the body |
| 34 | "Some truths are … always possible" is false. A classical world admits a treatable point only if it is the four-element algebra; a linear world only if its maximum is isolated from below. | 491, 513–514 | False statement | Postulate saturates the body |
| 51 | Which worlds admit a truth: a point is treatable iff its non-maximal affirmations lie under one affirmed coatom, so the organ sits just below `M`. No coatom or three coatoms means no truth in any world; a finite world admits one iff it has an intermediate degree and at most two coatoms; the open regions of a `T₁` space iff it has exactly two points, so the line and the plane admit none. | 433, 488–491, 513–514 | Observation (generalizes 34) | Postulate saturates the body |
| 71 | The points of Book VI are exactly the prime degrees (`ΣE₀` of a point is prime, and every prime gives a point); every coatom is prime; atonic worlds are the frames without primes. | 438–445 | Observation | — |
| 72 | The complete classification: a world admits a truth iff it has an isolated maximum over a point, or two coatoms that cover everything below the maximum. No hypothesis on the frame; completes 34 and 51. | 433, 491, 508 | Observation (refines Finding 34's "always possible") | Postulate saturates the body |
| 73 | Three degrees that pairwise join to `M` forbid a truth; a product of two non-trivial worlds admits one iff both factors have an isolated maximum, and a product with three non-trivial coordinates never does. | 491 | Observation | — |
| 74 | A new maximum on top of a world `L` admits a truth iff `L` has a point (the real line gains one; the atonic world does not); both side conditions of the exact answer for coatomic worlds with enough points are needed (`2 × 2 × B`, atonic with a new top). | 491 | Observation | — |
| 50 | Lemma 1 of the Book IV appendix, "if A and B appear in a world, their product also appears within it", is false for worlds closed under Badiou's conditions: for every strong limit `κ > ℵ₀`, inaccessible ones included, there is a closed world of size `κ` with two sets whose product, and the graph of every function between them, is missing. The lemma slides from dissemination `∪A` to binary union; pairing must be added. The derivation of logical completeness from the size of worlds (p. 341) fails with it, though its conclusion holds trivially in every world. | 320, 341, 345–346 | False statement | Closure conditions omit pairing |
| 33 | The argument for the possibility of an organ fails at both steps: its first step is formula 8 again, and a supremum of non-maximal degrees can be maximal. | 491 | Invalid argument | Amphiboly; order theory |
| 2 | The transcendental functor is not a presheaf on elements, because restriction is not a function, yet Badiou calls it a sheaf. | 290, 295 | Ill-defined | Amphiboly |
| 18 | Whether a body "treats a point" depends on which of several envelopes is chosen, so "organ" is not well defined. Repaired by comparing atoms. | 488–490 | Ill-defined | Amphiboly |
| 27 | The present as a predicate, `π = ε → ( )`, is just existence after the event; it does not track incorporation. | 453 | Ill-defined | — |
| 32 | Every inexistent element is incorporated into the body, including what died in the event; "consequential" and "active element" have to exclude the dead. | 491, 508, 581 | Definitional gap | — |
| 40 | "For all" is not the counter-envelope `ΠA_P`: with elements that have degrees of existence, that formula is `µ` for every property of every object, because the proper inexistent counts as a counterexample. The world's own value is `Π_a (Ea ⇒ P(a))`; "there exists" as the envelope is exactly right. | 179–181 | Missing clause (existence) | Elements vs. degrees of existence |
| 13 | The definition of "fact" omits `EA ≠ µ`; without it a "fact" sublates the inexistent. Badiou's argument on p. 393 supplies the clause. | 392–393 | Omitted clause, supplied by the argument | — |
| 12 | Inside one transcendental indexing every singularity obeys the law that defines a *weak* singularity, and a strong singularity forces `M = µ`. The event needs a second state of the world. | 393–395 | Confirmed; Badiou says so himself | — |
| 28 | With the Greater Logic's `⇒` and `¬`, every `¬ε ⇒ X` is maximal after the event: the obscure matheme ignores its full Body and Furet's formulas are valid *ex falso*. | 57–61 | Missing structure | Needs two states, like 12 |
| 30 | Inside one world the traces of art, science and love are empty or impossible; across an event they are Book V's absolutization, and the amorous encounter abolishes "no relation". | 73–77 | Missing structure | Needs two states, like 12 |
| 24 | Atonic worlds are said to be "formally demonstrable", but no example is given; every classical example in the book has points. Supplied: the regular degrees of the binary tree (Cohen forcing). | 420, 444–446 | Missing example, filled | — |
| 16 | Even with a unique inexistent, what an event destroys can be the site itself. | 379, 395–396 | Overstatement | Missing premise |
| 3 | P.6 does not need the postulate of materialism, though Badiou says it is built on it. | 262 | Overstatement | — |
| 10 | The proof of P.8 ("a relation does not create difference") goes through the notation `a ⌠ p`, which names an atom and is realized by an element only under the postulate. The postulate is a stated hypothesis (P.8 is about objects), so nothing is hidden. | 338 | Notational remark | Notation `a ⌠ p` |
| 21 | The verification of interior axiom A-int3 never uses the homomorphism property, which is what makes it true. | 443 | Proof gap, true theorem | — |
| 22 | The atonic-world theorem never checks that its candidate isolate differs from `µ`. | 446 | Proof gap, filled | — |
| 20 | Points are said to "conserve the reverse"; they do not in any non-classical world. Harmless. | 439–440 | False remark | — |
| 26 | The operations are counted as four, with negation named twice; the fifth is extinction. | 49 | Wording slip | — |
| 31 | The amorous trace is `u ≤ m, f` in the text and `m, f ≤ u` in Table 1.1; these are not equivalent. | 74, 77 | Inconsistent wording | — |
| 56 | Read as forcing, the Greater Logic's `⇒` gives a world of conditions whose statements are regular degrees, so a classical atonic world with no points, while the generic point lives in the world of conditions: a truth is a point of the information, never of the statements. The names form an object with no inexistent. This is our reading, not Badiou's text. | 69–72, 586 | Reading, machine-checked | Interpretive choice (17.1) |
| 57 | "The event fixes the measure" (`ε ⇒ {St (A) = α}`): in Cohen's world every trace, even the empty condition, forces `¬CH`; the choice of conditions fixes the measure, and errancy lives between choices. | 72 | Imprecise | Which object fixes |
| 58 | Errant needs an infinite `A` (for finite `A` the measure is `2ⁿ`); Cantor and König bound it, so it is never `ℵ_ω` for countable `A`; p. 549's "more or less arbitrary" holds only with its "more or less". | 69–70, 549 | Observation | — |
| 59 | Resurrection: every point is carried along every change of world (eternity is cheap); the exact criterion for treatment is `resurrects_iff_coatom`; the new event, trace and body are irrelevant; nothing returns into a truthless world. | 65–67 | Observation | — |
| 60 | "What suspends the consequences of a truth cannot simply amount to a change in the rules of appearing" (p. 66) fails: the change from a two-place to a three-place world alone suspends a truth, and the truth returns when the logic does. | 66 | False statement | Change of logic vs act |
| 61 | Book I needs uniqueness of the postulate at exactly one place, the trace, and formula 8 is that place: under existence alone the body treats a point iff it is treatable and the trace has no clone; one clone makes the present empty. Badiou's "the formal distortion … does not carry over into the consequences" (p. 534) is false for treatment as written. | 487, 534 | False statement | Existence vs uniqueness (Amphiboly) |
| 62 | Read "other than `ε`" up to atoms and uniqueness is not needed; treating is not invariant under isomorphism of worlds (a doubled object is isomorphic and treats nothing). | 250–251, 488 | Observation | Amphiboly |
| 63 | Without existence the body matters in both directions, at the price of depending on presentation; the first answer to whether any weakening of the postulate makes the body matter. | 52, 534 | Observation | — |
| 64 | Book I's negative results ("no truth in this world") need only that the trace can be restricted to every degree. | 491 | Observation | — |
| 65 | Veilahti's two halves (Grothendieck, atomistic) both hold automatically in Badiou's format; the cut that bites is existence against uniqueness, p. 251 against pp. 534–535. (Our reading of Veilahti rests on paraphrases; two statements as reported fail.) | 250–251, 534–535 | Observation | Existence vs uniqueness |
| 66 | Badiou's protocol of evaluation needs no postulate of materialism: it computes the topos value for every object. The logic of a world does not depend on the postulate; the postulate matters for relations and points. | 181–182, 548 | Observation (sharpens 11 and 40) | — |
| 67 | Geometric statements (and, or, exists) travel exactly along every change of world; positive ones (also for all, implies and not with a geometric hypothesis) can only gain. | 66, 171–172 | Observation | — |
| 68 | Denials, double denials and infinite "for all" do not travel: "not" gains, "not not" loses an absolute truth, and a point affirms every instance of a universal statement but not the statement. | 107, 168, 181 | Observation | World-relative reverse |
| 69 | A change of world keeps the whole logic exactly when it is a complete Heyting homomorphism (an open map of locales); every one out of a Boolean transcendental is. | 171, 181 | Observation | — |
| 70 | The invariants (geometric content, our reading of pp. 76, 521) travel; the present does not. Refines 59 and 60: "no truth is lost" is right for invariants, "only an act suspends" is wrong for the present. | 65–67, 76, 520–521 | Observation | Change of logic vs act |
| 48 | Of the inexistent, "from the point of view of appearing x is absolutely non-identical to itself": under the literal clause for negation this makes "something is not identical to itself" `M` and the law of identity `µ` in every world. In the topos both are reversed; Badiou's self-correction in the same sentence ("it does not let any identity to another appear") matches the topos. | 247 | Inconsistent wording (self-corrected) | Elements vs. degrees of existence |
| 4 | "Real atom" is defined by a *single* prescribing element, contradicting P.2 on the next page. | 250–252 | Inconsistent wording | Amphiboly |
| 5 | Lemma Ψ cites P.5 for a step that needs P.6. | 264 | Citation slip | — |
| 19 | `Id(x, ε) ≤ Eε` is credited to P.2; it is P.1. | 484 | Citation slip | — |
| 6 | The onto-logical order `<` is only a preorder on elements. Badiou flags this himself. | 258–259 | Observation | Amphiboly (flagged) |
| 8 | The sheaf structure Badiou attributes to objects exists for *every* `T`-set and needs no materialism. The postulate's content is that every section comes from an element. | 289–295 | Reframing | — |
| 11 | "A world … is a Grothendieck topos" is true on the text's own wording (the category of sheaves, p. 295) once the sheaf of Finding 2 is repaired. For objects with Book IV relations as arrows it is false under the existence reading of the postulate (no initial object) and true under the strict reading or up to atoms. | 295, 548 | True on the text's wording; one of four readings fails | Amphiboly (that reading) |
| 49 | Book IV's relations (p. 337) are exactly, up to atoms, the predicates on `A × B` that the world's logic counts as total and functional with value `M`; conservation of existence is totality, conservation of localization is automatic. The converse needs the postulate on the target ("resistance of matter", p. 336), and a counterexample shows it cannot be dropped. With the literal "for all" of p. 181 no predicate is total. | 301, 336–342 | Reframing | — |
| 14 | In a non-Boolean world the table's last column gives `µ` for facts and weak singularities alike. | 395 | Observation | — |
| 25 | Points summarize a world only if it has enough of them; a classical world has enough exactly when it is a power set, and its point space is always discrete, so "being in" and "being an element of" coincide there. | 414–415, 441 | Observation | — |

Of the nine false statements (1, 7, 9, 15, 17, 23, 29, 34, 50), four come
from the amphiboly, two from the way the postulate of materialism saturates
a body with elements of every degree, and one from closure conditions on
worlds that are too weak for the proofs that use them. Of the three ill-defined notions, two
come from the amphiboly. A fidelity audit (`Audit.lean`, Section 17)
reclassified four earlier findings: 11 used to be listed as a false
statement, 10 as a hidden premise and 13 as a definitional gap, and 7 is
false for a different reason than first reported. Section 16 explains why a single confusion has
so many consequences, and why a proof assistant finds every instance of it.

## 3. A reader's guide to the mathematics

This section explains, without formulas where possible, the handful of
mathematical ideas the rest of the paper relies on.

**Frames (complete Heyting algebras).** Badiou's *transcendental* is a scale
of degrees on which a world measures how much things appear. A frame is a
set of degrees with an order (`p ≤ q`, "at most as much as"), a least degree
`µ` and a greatest `M`, a conjunction `p ∩ q` (the largest degree below
both) and an envelope `ΣB` for every collection `B` (the smallest degree
above all of them), with conjunction distributing over envelopes. The
two-element scale `{0, 1}` (Lean's `Prop`) is the simplest frame; the real
interval `[0, 1]` and the open sets of any space are others.

**`T`-sets (Ω-sets).** Badiou's *object* starts from a set `A` and a
function `Id(x, y)` giving each pair of elements a degree of identity in
the frame `T`. Logicians call such a structure a `T`-valued set or Ω-set;
Dana Scott, Michael Fourman and Denis Higgs studied them in the 1970s. The
degree `Id(x, x)` measures how much `x` exists.

**Atoms and real atoms.** An *atom* is a way of picking out "at most one
thing, up to appearing": a function that assigns each element a degree of
belonging, subject to two axioms. Each element `a` gives an atom, "how
identical to `a`", written `Id(a, -)`. The atom is *real* when it comes from
an element in this way. Two different elements can give the same atom; that
is the source of most of what follows.

**Sheaves.** A sheaf is a rule that assigns to each region (here, each
degree `p` of the frame) a set of "local pieces", together with ways to
restrict a piece to a smaller region, such that compatible pieces glue
together, in exactly one way, into a piece over the union. The textbook
example is continuous functions on open sets: functions that agree on
overlaps glue to a unique function on the union. Badiou's "complete form of
the onto-logy of worlds" is a gluing theorem of this kind.

**Categories and toposes.** A category is a collection of objects with
arrows between them that compose. A *Grothendieck topos* is a category
equivalent to the sheaves on some space-like structure. Every topos has, in
particular, an *initial object*: an object with exactly one arrow to every
other object, as the empty set has exactly one function to every set. That
single requirement is enough to refute the topos claim on its most
tempting reading, where the arrows of a world are Badiou's relations
(Section 11).

**Counterexamples.** To refute "for every object, there is exactly one `ε`
such that …", it suffices to build one object and two different `ε`. Most
counterexamples in this paper are tiny. One recurs so often that we name
it. **The twins** is the object with three elements `{0, 1, 2}` over the
two-element scale, where `0` and `1` exist fully and are absolutely identical
to each other, and `2` does not exist at all. Think of two "typical
anarchists" in Badiou's demonstration, perfectly interchangeable in the
world of the demonstration though they are two different people, together
with someone who does not appear in it. The twins satisfy the postulate of
materialism (`Counterexample.materialist`), and they refute Findings 1, 17
and 18.

---

# Part II. The book, in order

## 4. The transcendental (Book II)

### 4.1 What Badiou says

Book II begins with a problem of possibility, posed in deliberate contrast
to Kant: not how synthetic judgments are possible, but "how is it possible
that the neutrality, inconsistency and indifferent dissemination of
being-qua-being comes to consist as being-there? … Why and how are there
worlds rather than chaos?" (p. 101). Badiou's answer is that every world
carries a *transcendental*, a structure of evaluation that is "altogether
anterior to every subjective constitution, for it is an immanent given of
any situation whatever" (p. 101). Unlike Kant's, this transcendental belongs
to the world, not to a knowing subject, and there are as many of them as
there are worlds.

The contrast with being is sharp. In set theory, by the axiom of
extensionality, "the slightest local difference … entails an absolute
global difference" (p. 155): two sets that differ in one element are simply
different. Appearing is not like that. Things in a world "can differ more or
less, resemble one another, be nearer or farther" (p. 156). Badiou therefore
posits a *function of appearing* `Id(α, β)` measuring "the extent to which,
in terms of the logic of the world, we can say that the multiples α and β
appear identical", and a scale for its values: "it is this scale that we call
the transcendental" (p. 156).

This passage is worth keeping in mind for the rest of the paper. From the
first page of the Greater Logic, Badiou distinguishes two kinds of identity:
the all-or-nothing identity of being (extensionality) and the graded identity
of appearing (`Id`). Most of what goes wrong later is a confusion of the two.

The formal exposition (Section 3 of Book II, pp. 153–190) then lists what
the scale must have:

- an order `≤`, which need not be total, so two degrees can be incomparable
  (pp. 157–159);
- a minimum `µ`, the degree of non-appearing (pp. 159–160);
- a conjunction `p ∩ q`, the greatest degree below both (pp. 160–163);
- an envelope `ΣB` for *every* subset `B` of degrees, its least upper bound
  (pp. 163–165), with conjunction distributing over envelopes,
  `p ∩ ΣB = Σ{p ∩ b | b ∈ B}` (pp. 165–166).

From these he defines the *reverse* of a degree, `¬p = Σ{q | p ∩ q = µ}`
(p. 167), and the *dependence* of `q` on `p`, `p ⇒ q = Σ{t | p ∩ t ≤ q}`
(p. 171), and studies *classical* worlds, in which the logic of appearing is
classical:

> "–the 'law' of double negation, or ¬¬p = p;
> –the 'principle' of the excluded middle, or p ∪ ¬p = M;
> –the equation ¬p = µ has only one solution, which is M." (p. 187)

Ontology itself, Badiou notes, is a classical world; many worlds of
experience, such as his autumn evening by a country house, are not
(pp. 184–185).

### 4.2 What the formalization confirms

Badiou's four conditions say exactly that `T` is a *frame*, also called a
complete Heyting algebra. Mathlib has this notion as `Order.Frame`, so all of
Book II §3 becomes one assumption, `[Order.Frame T]`. `Transcendental.lean`
checks that the translation is faithful by proving the small propositions
Badiou proves along the way: P.0 (`p ≤ q ↔ p ∩ q = p`, p. 162), uniqueness
of the minimum (p. 160), distributivity in his form (`inf_envelope`).

His reverse and dependence are taken literally as envelopes (`reverse`,
`dependence`) and shown to coincide with Heyting negation `pᶜ` and
implication `p ⇨ q` (`reverse_eq_compl`, `dependence_eq_himp`). His
properties `p ∩ ¬p = µ`, `p ≤ ¬¬p`, `¬¬µ = µ`, `¬¬M = M` and
`p ⇒ q = M ↔ p ≤ q` all follow. `classical_tfae` proves the equivalence of
the three characterizations of a classical world, along his own cycle of
implications 1 → 2 → 3 → 1.

### 4.3 A precision

The equivalence of the three classical properties holds when each is stated
for *all* degrees at once, which is how Badiou states them. Step 3 of his
proof applies the third property to the degree `p ∪ ¬p`, not to `p`. For a
single degree, double negation does not imply excluded middle: in the frame
of open subsets of the real line, the open interval `(0, 1)` satisfies
`¬¬p = p` but not `p ∪ ¬p = M`. This is a clarification, not an error.

### 4.4 What it means

Book II is correct. It is standard lattice and Heyting-algebra theory,
presented accurately and with Badiou's own names. Philosophically, the
formalization confirms his claim that the transcendental is a logic: a frame
*is* the algebra of truth values of intuitionistic logic, and classical logic
is the special case where it is Boolean. This holds for the whole world,
not just its algebra: a world's logic satisfies excluded middle for every
property of every object exactly when its transcendental is Boolean
(`excludedMiddle_iff`, Section 11.5). Badiou's thesis that "logic" and
"appearing" are one and the same thing (p. 101) has a precise mathematical
content: each world comes with its own algebra of truth values, and the
logic of that world is the logic of its algebra. Badiou says so in so many
words, "There is no logic but the logics of worlds" (p. 173), and Section
11.5 proves it in the strongest available sense: in the topos that a world
is, the object of truth values is the transcendental itself.

---

## 5. Objects, atoms and the postulate of materialism (Book III, §§1–6)

### 5.1 What Badiou says

A set `A` *appears* in a world when each pair of its elements receives a
degree of identity `Id(x, y)` in the transcendental. Two axioms govern it
(p. 244): symmetry, `Id(x, y) = Id(y, x)` (Ax. Id.1), and a transitivity of
identity, `Id(x, y) ∩ Id(y, z) ≤ Id(x, z)` (Ax. Id.2). Badiou deliberately
omits reflexivity, so that the degree to which a thing is identical to itself
is a variable quantity, its existence:

> "We will call degree of existence of x in the set A, and thus in the world
> m, the value taken by the function Id(x, x) in the transcendental of this
> world." (p. 246)

"Existence", in this book, is therefore not being. A being either belongs to
a set or not; it *exists*, in a world, to some degree. Its existence "is not
at all an absolute term, because it depends not only on the transcendental
T, but on the function of appearing" (p. 246). The four theses that close the
analytic make the point: "What exists in a world is a pure multiple. … That a
multiple exists is nothing but the contingent indexing of this multiple on
the transcendental. Therefore, existence is not" (p. 300).

Next come the *atoms*. A phenomenal component of `A` is a function
`π : A → T`, the degree to which each element belongs to some region of the
appearing (p. 247). An atom is a component that contains, in appearing, at
most one thing. The conceptual definition reads:

> "we call 'atom of appearing' a component of a being A which appears in a
> world such that, if two ontologically distinct elements of A, x and y, both
> belong absolutely to this component, then x and y are absolutely identical
> in the world." (p. 216)

The definition already allows that "two ontologically distinct elements"
may belong to one atom, provided they are absolutely identical *in the
world*. Badiou says so outright: "an atom of appearing can be an
ontologically multiple phenomenal component" (p. 216). His example is the
two foreground columns of Hubert Robert's round temple, "sufficiently
identical in their pictorial execution to enter into an atom of appearance"
(p. 216). The formal axioms are (pp. 248–249):

> Ax. α.1: α(x) ∩ Id(x, y) ≤ α(y)
> Ax. α.2: α(x) ∩ α(y) ≤ Id(x, y)

Every element `a` prescribes an atom, `a(x) = Id(a, x)`, which measures how
identical each element is to `a` (p. 250). The central question of Book III is the converse: is every
atom prescribed by an element? Badiou answers yes, and calls the answer a
postulate:

> "We are dealing here with a postulate, which we will call the 'postulate
> of materialism', that can be simply stated as follows: every atom of
> appearing is real." (p. 218)

He insists that it is a decision, not a deduction: "We have reached the
point of a speculative decision, for which there is no transcendental
deduction. This decision excludes that appearing may be rooted in something
virtual" (p. 219). Its slogan is "There where the one appears, the One is"
(p. 219). In the formal exposition it "is directly opposed to the Bergsonist
or Deleuzean presupposition of the primacy of the virtual" (p. 251). An
*object* is then a set with a function of appearing in which every atom is
real (pp. 220, 251).

### 5.2 What the formalization confirms

`Object.lean` defines `Appearing T A`, a set with `Id : A → A → T` and the
two axioms, and existence `E x := Id x x`. Mathematicians call such a
structure a `T`-valued set; Badiou does not use the name, but the match is
exact.

- **P.1** (p. 247), `Id(x, y) ≤ Ex ∩ Ey`, "One cannot be 'more identical'
  to another than one is to oneself", is `Appearing.P1`, proved by Badiou's
  own four lines. A consequence Badiou draws immediately is that what does
  not exist is not identical to anything: "what inexists in a world is not
  identical in it to anything" (p. 247).
- Atoms are `IsAtom`, and every element prescribes one (`atomOf_isAtom`,
  p. 250).
- **P.2** (p. 252): `a` and `b` prescribe the same atom exactly when
  `Ea = Eb = Id(a, b)`, that is, when they exist equally and are exactly as
  identical as they exist (`Appearing.P2`).

### 5.3 What fails: the definition of "real atom" (Finding 4)

The formal definition of a real atom reads:

> "If a given atom, defined by the function a(x), is identical to a single
> atom of the type a(x)—in other words, if there exists a single a ∈ A such
> that for every x ∈ A we have α(x) = a(x) = Id(a, x)—we will say that the
> atom α(x) is real." (p. 250)

Read literally, "there exists a single a" requires *exactly one*
prescribing element. One page later Badiou says the opposite:

> "It does not follow from this that two ontologically different elements a
> and b prescribe different atoms. 'Atom' is a concept of objectivity, hence
> of appearing, and its laws of difference are not the same as those of
> ontological difference. … two individuals of this group can perfectly
> well prescribe the same atom, provided that both are typical or generic
> anarchists" (p. 251)

and P.2, on the following page, states exactly when two elements prescribe
the same atom. The conceptual exposition agrees with p. 251: an atom "can be
an ontologically multiple phenomenal component" (p. 216).

So the text contains two incompatible definitions of "real". We formalize
the one that the surrounding text, the examples and P.2 require: an atom is
real when it is prescribed by *some* element (`Appearing.IsReal`), and the
postulate is `Appearing.Materialist`. Section 17.2 formalizes the literal
reading as well and shows what it costs.

**Remark R1 (the slide begins in P.2).** Badiou's proof of P.2 ends:
"Through anti-symmetry, the contrast between (I) and (II) gives us the
following: Id(a, x) = Id(b, x), that is by the definition of real atoms,
a(x) = b(x), or a = b" (p. 252). The conclusion should be `a(x) = b(x)`, the
equality of atoms. The added "or a = b" asserts the equality of *elements*,
one page after Badiou explained that it does not follow. This is the first
appearance of the slide that produces most of the findings below.

### 5.4 What it means

The postulate of materialism is the philosophical hinge of the book: it is
where Badiou ties appearing back to being. The formalization makes its
content exact. It says that every "one" in appearing is the shadow of some
element. It does *not* say that each such "one" is the shadow of exactly one
element, and Badiou is right not to want it to, because then two distinct
beings could never appear perfectly identical in any world, which his
anarchists and columns show to be absurd. The relation between elements and
atoms is many-to-one. The postulate makes it onto, not one-to-one. Keeping
these two properties apart is the whole difficulty of the rest of the book.

---

## 6. Atomic logic and real synthesis (Book III, §§7–11)

### 6.1 What Badiou says

With the postulate in place, Badiou develops what he calls "the heart of the
Greater Logic" (p. 222), a theory of relations between the elements of an
object that are induced by their appearing. He announces its goal at the
start of the formal exposition:

> "This approach culminates in the demonstration that, under certain
> conditions, every (real, ontological) part of a multiple A possesses a
> unique envelope. This means, contrary to Kant's conclusions, that
> appearing authorizes real syntheses." (p. 243)

Three relations are defined.

- **Localization** (p. 253): `(a ⌠ p)(x) = a(x) ∩ p`, "what `a` is worth at
  degree `p`". It is again an atom, so under the postulate some element
  prescribes it, which Badiou writes `b = a ⌠ p` (p. 254).
- **Compatibility** (p. 255): `a ‡ b` when `a ⌠ Eb = b ⌠ Ea`, each localized
  on the other's existence gives the same atom. **P.3** (p. 256, converse in
  the appendix, pp. 271–273) shows this is equivalent to
  `Ea ∩ Eb ≤ Id(a, b)`: compatible elements are identical to the degree that
  they coexist.
- **Order** (p. 257): "We will say that a < b if a exists exactly as much as
  it is identical to b, that is if Ea = Id(a, b)." **P.4** shows this is
  equivalent to `a ‡ b` together with `Ea ≤ Eb`. **P.5** (p. 260): two
  elements with a common upper bound are compatible.

The section culminates in the *fundamental theorem of atomic logic*:

> "Given an objective region B of the support-set A of an object (A, Id), if
> the elements of B are compatible in pairs there exists an envelope ε of B
> for the ontological order-relation < defined on the object." (p. 263)

The proof goes through **P.6** (if `b ‡ b'` then
`b(x) ∩ b'(y) ≤ Id(x, y)`, p. 262), **lemma Ψ** (the function
`π(x) = Σ{Id(b, x) | b ∈ B}` is an atom, pp. 263–265), the postulate (so
`π` is prescribed by some element `ε`), and **lemma e(Ψ)**
(`Eε = Σ{Eb | b ∈ B}`), which shows that `ε` is the least upper bound.

### 6.2 What the formalization confirms

All of it. `Object.lean` proves `loc_isAtom`, `exists_loc_element`, `P3`
(both directions), `P4`, `Le_refl`, `Le_trans`, `P5`, the localization
characterization of order from the second appendix (`Le_iff_loc`), `P6`,
`lemmaPsi` and `P7`. Badiou's arguments go through essentially as he writes
them; the algebra is careful and correct. This is the strongest part of the
book's mathematics. Philosophically, P.7 is Badiou's answer to Kant: a region
of appearing whose parts agree pairwise has a real unity *in being*.

### 6.3 What fails, and why

**Finding 6: `<` is a preorder, not an order (acknowledged by Badiou).**
Antisymmetry fails for elements. If `a < b` and `b < a`, then `a` and `b`
prescribe the same atom, but they need not be the same element; in the twins
example, `0 < 1` and `1 < 0` while `0 ≠ 1`. Badiou sees this, and his warning
is the clearest statement in the book of the distinction that matters:

> "We need to show that a = b. But watch out! We must be on guard here
> against the ontological amphiboly, the double reference of the letters 'a'
> and 'b'. The equality a = b that we're dealing with is not the ontological
> identity of the elements a and b considered in their pure multiple-being.
> It is the identity in appearing, or the purely logical identity, of the
> atoms a(x) and b(x) prescribed by the elements a and b." (pp. 258–259)

`Le_antisymm` proves exactly this corrected statement. We record the point
because it has a consequence Badiou does not draw here: any element defined
as "the least" or "the greatest" for `<` is unique only up to prescribing
the same atom. In particular the envelope of P.7 is not unique, despite the
"unique envelope" promised on p. 243 (**Remark R2**). The correct statement,
that any two envelopes prescribe the same atom, is
`envelope_atom_unique` (`Body.lean`).

**Finding 3: P.6 does not need the postulate.** Badiou introduces P.6 with
"It is obviously constructed on the basis of the postulate of materialism"
(p. 262). The Lean proof (`Appearing.P6`) uses only Ax. Id.1–2 and P.3. In
fact, in the whole of Book III §3, the postulate is used in exactly two
places: to say that a localization `a ⌠ p` is realized by an element, and to
turn the atom `π` into the element `ε` in P.7. Everything else holds for any
`T`-valued set.

**Finding 5: a citation slip.** In lemma Ψ the step
`Id(b, x) ∩ Id(b', y) ≤ Id(x, y)` is introduced with "We may therefore apply
the result contained in Proposition P.5" (p. 264). That inequality is P.6.

### 6.4 What it means

Finding 3 sharpens the philosophical picture. Atomic logic, the theory of
how appearing structures being through compatibility and order, holds for
*any* `T`-valued set, materialist or not. Materialism enters only at the
moment of *synthesis*, when a region of appearing must be gathered into an
actual being. That is a more precise and arguably more interesting thesis
than the one Badiou states. The postulate does not shape the logic of
appearing at all; it guarantees that appearing's syntheses are realized in
being.

---

## 7. The transcendental functor (Book III, Scholium)

### 7.1 What Badiou says

The scholium, "as impressive as it is subtle", is the climax of Book III.
Badiou now runs the analysis in reverse, from the transcendental to the
object, and slices an object into "rigorously homogeneous existential
strata" (p. 277): for each degree `p`, the elements that exist exactly to
degree `p`.

> "The 'transcendental functor' of the object (A, Id), written FA,
> associates to every element p of T the part of A composed of x's such that
> Ex = p. That is, FA(p) = {x/x ∈ A and Ex = p}" (p. 289)

His running example is the battle of Gaugamela: the Persian centre is sliced
into strata by the units' effective combat capacity, and "military genius
is really the genius of the transcendental functor" (p. 288). He also states
the aim in plain words: to assign to each degree "a typical element", and
"we also want this analysis to respect syntheses" (p. 278).

If `q ≤ p` and `y ∈ F_A(p)`, the localization `y ⌠ q` lies in `F_A(q)`
(p. 290). A *territory* of `p` is a set `Θ` of degrees with envelope `p`. A
*coherent projective representation* picks, for each `q ∈ Θ`, an element
`x_q` with `E x_q = q`, such that the chosen elements are pairwise
compatible. Then:

> "Under these conditions, there always exists only one element ε of
> FA(p)—p being the envelope of Θ—which is such that, for every q ∈ Θ, the
> localization of ε on q is uniformly equal to the element xq of the
> coherent representation, that is ε ⌠ q = xq." (p. 294)

He concludes in two steps:

> "Mathematicians, those unconscious ontologists, will say that the
> transcendental functor FA is a 'sheaf'." (p. 295)

> "A world, as a site of being-there, is a Grothendieck topos." (p. 295)

### 7.2 What the formalization confirms

`Functor.lean` proves:

- `lemmaD`, `E(a ⌠ p) = Ea ∩ p`, and `lemmaB`,
  `(a ⌠ q) ⌠ q' = a ⌠ (q ∩ q')`, from the appendix (pp. 290, 293);
- `restriction`: under the postulate, for `y ∈ F(p)` and `q ≤ p`, some
  element of `F(q)` realizes `y ⌠ q`;
- `compat_iff_matching`: Badiou's coherence condition `x_q ‡ x_q'` is
  *exactly* the standard sheaf-theoretic matching condition
  `x_q ⌠ (q ∩ q') = x_q' ⌠ (q ∩ q')`. His definition is the right one;
- `complete_form`: under the postulate, there is an `ε` with `Eε = p` and
  `ε ⌠ q = x_q` for every `q ∈ Θ`, and `ε` is the `<`-envelope of the
  `x_q`. Moreover, any two such `ε` prescribe the same atom.

So the existence half of the theorem holds, and Badiou's two-step proof
(pp. 294–295) is correct.

### 7.3 What fails: "only one element ε" (Finding 1)

The uniqueness claim is false. `Counterexample.not_unique` checks it on the
twins.

- Take the two-element scale and `A = {0, 1, 2}`, with `Id(x, y)` true
  exactly when neither `x` nor `y` is `2`. So `0` and `1` exist fully and
  appear absolutely identical; `2` does not exist.
- The postulate holds (`Counterexample.materialist`): the only atoms are
  "identical to `0`" (which `1` also prescribes) and the empty atom (which
  `2` prescribes).
- Take `p = M`, the territory `Θ = {M}`, and the representation
  `x_M = 0`.
- Then `ε = 0` and `ε = 1` both satisfy every condition of the theorem, and
  `0 ≠ 1`.

It is worth looking at where uniqueness enters Badiou's proof. It does not.
His argument establishes that the envelope `ε` from P.7 has the required
properties, and then the summary says "So there does indeed exist a single
element ε" (p. 295). Existence has been shown; uniqueness has only been
asserted. The proof is fine; the statement says more than the proof gives.

### 7.4 What fails: `F_A` is not a sheaf (Finding 2)

For `F_A` to be a presheaf, restriction must be a *function* from `F_A(p)` to
`F_A(q)`. The postulate only gives *some* element realizing `y ⌠ q`, and the
twins show there can be several. So "`y ↦ y ⌠ q`" is not a function on
elements, `F_A` is not a presheaf on elements, and the sentence "the
transcendental functor FA is a 'sheaf'" is not literally true for `F_A` as
defined. Badiou himself notes that "the transcendental functor is not exactly
a function" (p. 278), since it sends degrees to subsets, but he never
addresses the restriction maps.

The repair is standard: replace elements by the atoms they prescribe, or
equivalently identify elements that prescribe the same atom. On the
quotient, restriction is a function, lemma B gives functoriality and
`complete_form` gives existence and uniqueness of gluing. Section 8 carries
this out. The gap was identified informally by Veilahti ("Alain Badiou's
Mistake", arXiv:1301.1203). The formalization locates it exactly: the
missing step is the quotient, and its symptom is the missing uniqueness.

### 7.5 What it means

Badiou's own philosophical gloss on the theorem is that "there exists an
intelligible correlation from the transcendental towards the pure
multiplicities whose being-there it regulates, the sheaf" (p. 295). The
correlation exists, but it runs to *atoms*, not to elements. Appearing can
recover a being only up to what appearing can tell apart. When two beings
are indistinguishable in a world, the world's logic cannot choose between
them, and no theorem about appearing can say "the" one of them. This is the
ontological amphiboly again, and here, unlike in P.4, Badiou did not guard
against it.

---

## 8. Repairing the scholium: the sheaf of atoms

### 8.1 The construction

`Sheaf.lean` carries out the repair suggested in Section 7.4 and finds that
it changes how the postulate of materialism should be understood.

The *extent* of an atom `α` is the envelope of its values, `Σ_x α(x)`. For
the atom of an element, the extent is that element's existence
(`extent_atomOf`). Let `Sec(p)` be the set of atoms of extent `p`, with
restriction to `q ≤ p` given by localization, `α ↦ α ∩ q`.

- Restriction maps `Sec(p)` into `Sec(q)` (`res_mem`), is the identity at
  `p` (`res_self`), and composes (`res_res`). So `Sec` is a presheaf on `T`.
- **Sheaf condition** (`sheaf_condition`): for every territory `Θ` of `p`
  and every matching family `s_q ∈ Sec(q)`, there is *exactly one* atom over
  `p` restricting to each `s_q`. Uniqueness is genuine here, because atoms
  are functions and two atoms with the same values are equal.
- **No postulate is used.** Every `T`-valued set, materialist or not,
  carries this sheaf of atoms.
- **What the postulate adds** (`materialist_iff_sections`): the postulate of
  materialism holds exactly when every section over every `p` is the atom of
  some element `a` with `Ea = p`.

### 8.2 What it means (Finding 8)

Badiou presents the sheaf as a *consequence* of materialism. The
formalization shows that the sheaf is there in any case, as the sheaf of
atoms of appearing; materialism is the further claim that this sheaf is
*exhausted by being*, so that every section of appearing is prescribed by an
actual element. In the theory of Ω-sets this is precisely the definition of
a *complete* Ω-set (Fourman and Scott), with atoms playing the role of
"singletons". So:

- the postulate of materialism is a completeness axiom;
- Badiou's "onto-logy of worlds" is the classical equivalence between
  complete Ω-sets and sheaves;
- the postulate does no work in atomic logic (Section 6) and none in
  producing the sheaf. It does one thing: it guarantees that the sheaf has
  enough elements.

This is, we think, the single most useful clarification the formalization
offers about Book III. Badiou describes the postulate as the point where
"the One (the atom) is the quilting point of appearing within being"
(p. 218). In precise terms, the quilting is surjective (every atom has an
element behind it) but not injective (an atom can have many elements behind
it), and the structure of appearing, the sheaf, exists whether or not the
quilting holds.

---

## 9. The ontology of worlds (Book IV, §1)

### 9.1 What Badiou says

Book IV "completes the Greater Logic" (p. 299) by asking what lies
*between* objects. Its first question is quantitative: how large is a world?
Badiou rejects Kant's verdict that the finitude or infinity of the world is
undecidable: "We will propose a demonstration, not just of the infinity of
every world, but of this infinity's type: the cardinal of a world is an
inaccessible cardinal" (p. 300).

Ontologically a world `m` is a set, and Badiou imposes three closure
conditions, each justified as a refusal of transcendence. It is
*transitive* (the elements of its elements are in it), or else "the being
of the world, its matter, would be out of the world 'from below'" (p. 332).
It is closed under *dissemination*, `A ∈ m → ⋃A ∈ m` (p. 332). It is closed
under *totalization*, `A ∈ m → P(A) ∈ m`, since otherwise "the structuration
of the world … would be out of the world 'from above'" (p. 333). From these
he argues, using Cantor's theorem, that no element of a world is as large as
the world, that every world is infinite, and finally:

> "So, finally, it is firmly established that the magnitude of any world
> whatever is only measurable by an inaccessible infinite cardinal. This is
> the principle of inaccessible closure that governs the ontology of
> worlds." (p. 334)

### 9.2 What the formalization confirms

`Worlds.lean` works with Mathlib's model of ZFC sets (`ZFSet`).

- `card_lt_of_mem`: every element of a closed world is strictly smaller than
  the world. Badiou's Cantor argument (pp. 333–334) is correct.
- `two_pow_card_lt`: even `2^|A|` stays below `|m|`.
- `aleph0_le_card`: a nonempty closed world is infinite. Correct.
- `closedWorld_element_bounds` (`Audit.lean`): what the demonstration on
  pp. 333–334 actually establishes holds in every closed world. No element of
  the world, no power set of an element and no union of an element reaches
  the cardinality of the world.

### 9.3 What "inaccessible" means here (Finding 7)

The word "inaccessible" has a standard meaning in set theory: an uncountable
cardinal that is both a *strong limit* (below it, `2^κ` never catches up) and
*regular* (it is not the limit of a shorter sequence of smaller cardinals).
An earlier version of this paper read Badiou's claim that way and refuted it:
the set `V_(ω+ω)`, all sets built in fewer than `ω + ω` stages of the
cumulative hierarchy, is transitive and closed under `⋃` and `P`, but its
cardinality `ℶ_ω` is the limit of the countable sequence `ℶ_0, ℶ_1, …`, so
it is not regular (`not_inaccessible_vonNeumann`).

A fidelity audit of the definitions (`Audit.lean`) showed that this refutes
a claim Badiou does not make. He defines the word himself, in the dictionary:

> "Among the infinite cardinals, we will call 'inaccessible' those cardinals
> that cannot be obtained, on the basis of a smaller cardinal, by either of
> the two fundamental constructions of set theory: union … and the
> collection of parts" (p. 581)

and adds that "the infinite cardinal ℵ0 … is nevertheless inaccessible"
(p. 581; also p. 335). The standard notion excludes `ℵ0`, so this is not the
standard notion. It is an infinite strong limit, with no regularity
requirement (`IsBadiouInaccessible`). On this definition `ℵ0` qualifies
(`aleph0_badiouInaccessible`), every standard inaccessible qualifies
(`IsInaccessible.badiou`), and so does `V_(ω+ω)`
(`omega_omega_badiouInaccessible`). That counterexample is withdrawn.

**The claim is still false, on Badiou's own definition.** Statement 40 of
the appendix reads: "Ontologically, the dimension of any world, measured by
the number of multiples appearing within it, is that of an inaccessible
cardinal" (p. 575). That is, no *smaller cardinal* reaches the size of the
world by union or power set. Badiou's demonstration covers only the sizes
of the world's *elements*: none of them, nor their unions or power sets,
reaches the size of the world (`closedWorld_element_bounds`, true in every
closed world). The step from "no element reaches it" to "no smaller cardinal
reaches it" is where the argument fails, and `Inaccessible.lean` builds a
world that shows it.

- **The world `H`.** Call a set *good* when all of its iterated unions
  `⋃z`, `⋃⋃z`, … have fewer than `ℶ_ω` elements. `H` is the set of good
  sets of rank below `ω·3`. It is transitive and closed under union and
  power set, so it satisfies Badiou's closure conditions (`H_closed`), and
  every element of it has fewer than `ℶ_ω` elements (`card_lt_of_mem_H`).
- **Not too big**: `|H| ≤ 2^ℶ_ω`, by counting the elements of each rank
  (`card_H_le`).
- **But bigger than `ℶ_ω`** (`κ_lt_card_H`). For each `n`, choose any subset
  `u_n` of `V_(ω+n)`, and bury it under `n` singletons, `{{…{u_n}…}}`. The
  set of these buried subsets is good, because its `k`-fold union only
  reaches the `u_n` with `n ≤ k`, which are small. So it lies in `H`, and
  different choices give different sets. There are `∏ₙ 2^ℶₙ` choices, and
  by König's theorem this product exceeds `ℶ_ω`.

So `ℶ_ω < |H| ≤ 2^ℶ_ω`: the smaller cardinal `ℶ_ω` reaches the size of `H`
by a single power set, and `|H|` is not inaccessible even in Badiou's weak
sense (`statement40_false`). The intuition is simple once seen. Every being
in `H` is small, but `H` contains a great many different small beings,
built by combining small pieces at infinitely many levels, and the number
of such combinations outruns every bound that applies to the pieces.
Finding 7 therefore stands, with `H` in place of `V_(ω+ω)`: under either
notion of "inaccessible", not every world is measured by an inaccessible
cardinal.

**Remark R7: two notions of "inaccessible" in one entry.** The same
dictionary entry ends: "An inaccessible cardinal greater than ℵ0 is instead
absolutely gigantic and its existence is indemonstrable: it must be
prescribed by a special axiom" (p. 581; similarly p. 335). That is true of
the standard notion and false of Badiou's. `ℶ_ω` is an uncountable strong
limit whose existence is provable in ordinary set theory, and it meets his
definition. So Badiou defines one notion and describes the other.

**Inaccessibility and products.** The appendix to Book IV draws a further
consequence from inaccessibility: that a world contains the product of any
two of its sets. This fails on both readings of the word. For every strong
limit `κ > ℵ₀`, `ℶ_ω` and genuinely inaccessible cardinals included, there
is a closed world of size exactly `κ` without products (Section 10.5,
Finding 50).

### 9.4 What it means

The conclusion that every world is infinite survives, and with it Badiou's
argument against finitude. So does the element-level form of "inaccessible
closure": nothing that appears in a world, nor anything built from it by
union or power set, is as large as the world. That is what Badiou's
philosophical gloss actually needs. He uses inaccessibility as the mark of a
world's "operational immanence", meaning that "no transcendence governs the
intelligibility of these worlds" and that "it is clearly impossible to
construct in a world, either from below (dissemination) or from above
(totalization), anything whatsoever that may attain the numerical power of
that world" (p. 334). The machine-checked part of the theory delivers
exactly that. What it does not deliver is the stronger, cardinal-arithmetic
claim, which is false: a world can be much larger than every being in it,
and its size can be reached from below by a power set. The "almost
unrepresentable power of infinity" (p. 335) that Badiou attaches to that
claim belongs, moreover, to a notion he did not define (Remark R7). The
lesson is that a world's immanence is a property of its *operations*,
closure under dissemination and totalization, not of its *size*.

---

## 10. Relations, the inexistent and universal exposure (Book IV, §§2–4)

### 10.1 What Badiou says

**Relations.** Badiou follows Leibniz and Wittgenstein in subordinating
relations to their terms: "a relation is a connection between objective
multiplicities—a function—that creates nothing in the register of
intensities of existence, or in that of atomic localizations, which is not
already prescribed by the regime of appearance of these multiplicities"
(p. 301).
Formally:

> "A 'relation' from an object (A, α) to an object (B, β) is a function ρ of
> set A towards set B which satisfies, for every a ∈ A: Eρ(a) = Ea,
> ρ(a ⌠ p) = ρ(a) ⌠ p" (p. 337)

From this he derives P.8, "a relation does not create difference",
`α(a, b) ≤ β(ρ(a), ρ(b))` (pp. 337–338), and P.9–P.10: relations conserve
compatibility and order (p. 338).

**The proper inexistent.** Every object, Badiou argues, contains an element
that does not exist in the world at all, the mark within appearing of the
contingency of appearing. His example is the electoral law of Quebec between
1918 and 1950, under which "the 'Indians' have no electoral existence"
(p. 323). The conceptual exposition concludes:

> "given an object in a world, there exists a single element of this object
> which inexists in that world. It is this element that we call the proper
> inexistent of the object." (p. 324)

and claims that the formal calculus "will effortlessly show that, if we
accept the postulate of materialism, an object only admits of a single
proper inexistent" (p. 323). The formal argument (p. 342) is that the
function with constant value `µ` is an atom, so by the postulate some element
`Ø_A` prescribes it; and any element `a` with `Ea = µ` prescribes the same
atom, so "our element a and ØA are transcendentally identical" (p. 342).
Badiou adds that every relation sends `Ø_A` to `Ø_B`.

**Universal exposure.** A relation `ρ : A → B` is *exposed* by an object
`C` with relations `f : C → A` and `g : C → B` such that `ρ ∘ f = g`, and
*universally exposed* if there is an exponent through which every other one
factors by a single relation (p. 340). A world is *logically complete* if
every relation in it is universally exposed, and:

> "The second fundamental thesis of materialism can thus be stated as
> follows: from the fact that every world is ontologically closed (its type
> of infinity is inaccessible) we deduce that it is logically complete
> (every relation is universally exposed within it)." (p. 341)

The appendix (pp. 345–352) proves it in six lemmas: the product `A × B` is
in the world (Lemma 1), so is the graph `F_ρ` (Lemma 2), the graph with
identity `α ∩ β` is an object (Lemmas 3–4), the projections are relations
(Lemma 5), and the universal property holds (Lemma 6).

### 10.2 What the formalization confirms

`Relation.lean` defines relations, reading `ρ(a ⌠ p) = ρ(a) ⌠ p` as
"whenever `b` realizes `a ⌠ p`, `ρ(b)` realizes `ρ(a) ⌠ p`", since `a ⌠ p`
names an atom.

- **P.8, P.9, P.10** are proved (`P8`, `P9`, `P10`).
- Every relation sends inexistent elements to inexistent elements
  (`map_inexistent`).
- Under the postulate, every object has an element of existence `µ`
  (`exists_inexistent`), and all such elements prescribe the same null atom
  (`inexistent_atom`).
- **Universal exposure is a theorem, and a trivial one.** The graph with
  identity `α ∩ β` (`graphApp`) is an object (`graph_materialist`, Lemma
  4); the projections are relations (`fst`, `snd`, Lemma 5); every exponent
  factors through it by a unique relation (`universal`, Lemma 6). But the
  source of the relation is already a universal exponent, and the graph is
  isomorphic to it, so every world is logically complete whatever its size
  (Section 10.5).
- **Badiou's answer to an objection about the proper inexistent is right.**
  In the notes (pp. 546–547) Badiou reprints a message from a reader,
  Guillaume Destivère, who objected that a pure set `A`, indexed in the
  two-valued world of ontology by the Kronecker symbol (`Id(x, y) = 1`
  exactly when `x = y`), has no proper inexistent: the constant-zero atom is
  prescribed by no element, so "the Kronecker symbol does not verify the
  axiom of materialism" (p. 547). Badiou admits to "some very difficult
  moments" (p. 547) and replies with the "canonical classical exposition"
  `A* = {∅} ∪ {{x} | x ∈ A}`, where two sets are identical when they share
  an element. Both halves check out. The objection is correct
  (`Kronecker.kronecker_not_materialist`), and so is the reply:
  `A*` satisfies even the strict postulate, with `∅` as its unique proper
  inexistent (`Kronecker.star_strict`). Section 11.2 shows that this
  "tactic" is also the clue to Badiou's note on p. 548: `A` and `A*` are
  isomorphic in the topos of the world.

### 10.3 What fails: "the" proper inexistent (Finding 9)

The definite article is not justified. `twoInexistents_spec` gives an object
satisfying the postulate with two distinct elements of existence `µ`. The
Quebec example itself points the same way: "the 'Indians'" are many people,
each of whom, in that world, has no electoral existence and is identical to
nothing. In the formal model they are many inexistent elements, all
prescribing the one null atom.

The appendix makes the slide explicit. In Lemma 4, after showing that the
graph's atoms are real, Badiou adds that the prescribing element is unique.
If another element `(d, ρ(d))` prescribed the same atom as `(c, ρ(c))`, then
`c` and `d` would agree on every degree of identity, and so:

> "within the world, c and d appear identical. Uniqueness is thereby
> demonstrated." (p. 349)

Appearing identical is not being identical. The uniqueness claim is not
needed for the theorem (our proof of `graph_materialist` does without it),
and the step that establishes it is invalid. It is the most explicit single
instance in the book of the inference from "appear identical" to "are
identical".

**Remark R3.** The claim that every relation sends `Ø_A` to `Ø_B` (p. 342)
has the same form: "since, as we've just remarked, the nullity of existence
characterizes the proper inexistent of an object". What has been remarked
is that nullity of existence characterizes the proper inexistent's *atom*.
The true statement is `map_inexistent`: relations send inexistents to
inexistents.

### 10.4 A remark on the proof of P.8 (Finding 10)

Badiou's proof of P.8 begins "`a ⌠ α(a, b) = b ⌠ α(a, b)` (lemma A)" and
then applies `ρ` to both sides (p. 337). But `ρ` is a function on elements,
and `a ⌠ α(a, b)` is an atom. To apply `ρ` one needs an element realizing
that atom, which the postulate of materialism supplies. The Lean proof
(`P8`) therefore uses the postulate for the source object. An earlier version
of this paper called this a hidden premise. It is not: a relation goes "from an
object (A, α) to an object (B, β)" (p. 337), and an object satisfies the
postulate by definition (p. 251). What remains is a remark about notation.
Writing `ρ(a ⌠ p)` treats an atom as if it were an element, and the proof
goes through only because the postulate makes the atom realized.

### 10.5 What fails: the derivation from inaccessibility (Remark R4, Finding 50)

**What Badiou says.** Universal exposure is presented as a fact about the
size of worlds. A relation is "exposed" when a third object "composes a
commutative triangular diagram with the two initial objects" (p. 316), and
universally exposed when there is "an object of this world from which the
relation in question is seen as closely as possible" (p. 318). For the
relation between the earth and the sun, "One may for example maintain that
this 'universal' exponent is, in 'our' galaxy, the star Proxima Centauri"
(p. 318), because "I must be far enough away to 'see' the totality of the
relation without thereby leaving the world" (p. 319). Hence "The universal
exposition of a relation is clearly an index of the dimension of the world"
(p. 319), and "The connection between the dimension of a world and its
logical completeness is in fact entirely rigorous" (p. 320): "from the fact
that every world contains—in an ontological sense—an inaccessible infinity
of objects, it follows that every relation is universally exposed within it"
(p. 320). This is "the second fundamental thesis of materialism", by which
"we can affirm here too the subordination of the main properties of
appearing to the deepest determinations of multiple-being" (p. 320).

The appendix's proof (pp. 345–352) builds the graph `F_ρ` and needs it to
be a set of the world. Lemma 1 supplies the product `A × B`: the level of
an inaccessible "is closed for the fundamental operations of set theory,
namely ∪ (union), P (set of parts), as well as the separation, within a
set, of the elements of this set which have a given property", and
"Consequently, there exists on this level the union A ∪ B, the set
constituted by all the elements of A and all the elements of B" (p. 345).
Pairs are coded as `{a, {a, b}}` and separated "within the set
A ∪ (P(A ∪ B))", with injectivity left as an exercise: "I leave the
demonstration of this point to the inquisitive reader. It is very
instructive" (p. 346). The closure conditions of a world (pp. 332–333),
however, are transitivity, dissemination `∪A` ("the set of the elements of
the elements", p. 332) and totalization `P(A)`. The `∪` of Lemma 1 is first
named as dissemination and then used as *binary* union, a different
operation.

**The logical half is trivial** (`Exposure.lean`). On the precise
definition of p. 340, an exponent of `ρ : A → B` is an object `C` with
relations `f : C → A` and `g : C → B` such that `ρ ∘ f = g`, and a universal
exponent is one through which every other factors by "a single relation
that commutes the diagram" (p. 340). In categorical terms the exponents are
the cones over the one-arrow diagram `ρ`, and a universal exponent is its
limit. The limit of a single arrow is its source: `(A, id, ρ)` is an
exponent, any other `(C, l, m)` factors through it by `k = l`, and by
nothing else, since `id ∘ k = l` forces `k = l`
(`Relation.domain_isUniversalExposition`). Nothing about the world is used:
not its size, not its other objects, not even the postulate. So **every
world is logically complete, whatever its size** (`logicallyComplete`; for
Badiou's objects `objects_logicallyComplete`). Limits are unique up to
isomorphism, so every universal exponent is the source in disguise
(`IsUniversalExposition.exists_inverse`). Badiou's graph is an instance:
`a ↦ (a, ρ(a))` is a relation from `A` to `F_ρ` (`Relation.toGraph`), inverse
to the first projection (`fst_comp_toGraph`, `toGraph_comp_fst`), and under
it the second projection is `ρ` (`snd_comp_toGraph`); Lemmas 3–6, restated
in the terms of p. 340, say the graph is a universal exposition
(`graph_isUniversalExposition`). If "logically complete" is read more
ambitiously, as the existence of all small limits, it still holds in every
world, because a world is equivalent to a sheaf category
(`World.hasLimits`, Section 11.3).

**The set-theoretic half is false** (Finding 50). Separation costs nothing:
a subset of an element `X` of a closed world is an element of `P(X)`, hence
of the world by transitivity (`IsClosedWorld.mem_of_subset`). Binary union
is the problem. A closed world contains `A × B` for all its elements `A`,
`B` exactly when it contains `{a, b}` for all its elements `a`, `b`
(`Exposure.prod_closed_iff_pair_closed`), and Badiou's three conditions do
not give pairs:

> **Theorem** (`Exposure.exists_closedWorld_without_products`). For every
> strong limit cardinal `κ > ℵ₀` there is a closed world with exactly `κ`
> elements, and two of its sets `A`, `B`, such that no element of the world
> contains an ordered pair `(a, b)` with `a ∈ A`, `b ∈ B`, whether pairs are
> Kuratowski's or Badiou's `{a, {a, b}}`. So `A × B` is not in the world,
> and neither is the graph of any function from `A` to `B`.

The construction places two closed worlds side by side. For a transitive
set `x`, let `L(x)` be the union of `x, P(x), P(P(x)), …` (`Exposure.L`),
a closed world (`isClosedWorld_L`). Take `L(Z)`, where `Z` is the set of
Zermelo's numerals `∅, {∅}, {{∅}}, …` (`zermelo`), and `M(κ)`, the union of
`L(α)` over the ordinals `α < κ` (`Exposure.M`). The union of two closed
worlds is closed (`IsClosedWorld.union`), but a pair with one foot in each
lies in neither (`pair_not_mem_union`). With `A = {Z, {Z}}` and
`B = {ω, {ω}}`, the two halves never meet where it matters: `ω` contains the
von Neumann numerals and `Z` the Zermelo numerals, and a membership chain
can climb only one power set at a time (`chain_mem`), so neither can be
built inside the other's half. The world has exactly `κ` elements
(`card_world`), and `graph_not_mem_world` puts objects and a relation on
`A` and `B` whose graph is not in the world.

The theorem covers both readings of "inaccessible" (Section 9.3). Badiou's
own, an infinite strong limit, includes `ℶ_ω`
(`badiouInaccessible_world_without_products`). The standard one,
uncountable, regular and a strong limit, gives a closed world of
inaccessible size without products (`inaccessible_world_without_products`),
so the hypothesis cannot be rescued by taking the word in its textbook
sense. The one Badiou-inaccessible size not covered is `ℵ₀`, where the only
nonempty closed world is the hereditarily finite sets, which has pairs
(argued, not formalized). Add closure under pairs to the three conditions
and the appendix goes through (`graphSet_mem_of_pair_closed`,
`bprod_mem_of_pair_closed`).

Two details of Lemma 1. Badiou's pair is injective (`bpair_inj`), and the
exercise is "instructive" because it needs foundation: the bad cases would
give `a ∈ c ∈ a`. But the set from which he separates the pairs is one power
set too low. A pair `{a, {a, b}}` is a *subset* of `A ∪ P(A ∪ B)`, so an
element of `P(A ∪ P(A ∪ B))` (`bpair_mem_powerset`), and in general not an
element of `A ∪ P(A ∪ B)`: already for `A = B = {∅}`, the pair `{∅, {∅}}`
is not (`bpair_not_mem_badiouSet`). The slip is harmless once `P` is applied
once more.

**What it means.** Badiou offers the second thesis of materialism as the
global companion of the first: the postulate ties each atom of appearing to
an element of being, and the second thesis was to tie the completeness of a
world's logic to the size of its being. The formalization undoes the second
tie twice over. On the side of logic, completeness costs nothing. The
closest point from which the earth–sun relation can be "seen", in Badiou's
exact sense, is the earth itself: from the earth one sees the earth by the
identity and the sun by the relation, and every other viewpoint that sees
the relation, Proxima Centauri included, sees it through the earth in
exactly one way. There is no need to be "far enough away", and the
"overabundance" of a world (p. 321) plays no role. On the side of being, the
ontological closure Badiou does impose is too weak to deliver even the sets
his proof uses. A world closed under dissemination and totalization can
contain two beings without containing anything that pairs them, and such a
world is not exotic: it is two ordinary worlds side by side, of any
uncountable strong-limit size, inaccessible ones included. What the
appendix needs is pairing, an axiom about the *co-presence* of beings in one
world, not about its size. If anything the subordination runs the other way:
the logic of appearing guarantees universal exposure by itself, and what
being must supply, if relations are to exist as sets of the world, is that
any two beings of a world can be counted together as one. That is a
requirement of unity, not of infinity.

### 10.6 What it means

Book IV's theory of relations is sound, and its central result, universal
exposure, is correct. The failures are again located at the points where
Badiou speaks of "the" element that appearing picks out. The inexistent is a
good test case philosophically. Badiou wants it to be a single point of
being where the object touches nothingness. What the formalism gives is a
single *atom* of nothingness, which any number of beings can occupy. As we
will see in Section 12, the difference matters when the inexistent is asked
to do work: in the theory of the event, Badiou needs exactly one element to
rise from nothing, and something else to take its place. The world's own
logic adds a further precision (Section 11.5): of an inexistent element,
every statement and its negation both take the value `µ`, so nothing at
all can be said of it (`chiMap_val_of_bot`). And the relations themselves
are visible to that logic: up to atoms, they are exactly the predicates on
`A × B` that the world counts, with the value `M`, as total and functional
(Section 11.9).

---

## 11. Is a world a Grothendieck topos?

### 11.1 What Badiou says

The scholium ends with the book's most ambitious mathematical claim. First
the functor: "Mathematicians, those unconscious ontologists, will say that
the transcendental functor FA is a 'sheaf'" (p. 295). Then the world:

> "Therefore, considering the world as a whole, we have the category of all
> the sheaves that go from the transcendental T towards all the objects of
> type (A, Id), which are there in this world. … This structure is called
> the 'Grothendieck topos'. A world, as a site of being-there, is a
> Grothendieck topos." (p. 295)

This sentence is the hinge between the Preface, which places the whole
book "under the condition of the Grothendieck-event (or of Eilenberg, or
Mac Lane, or Lawvere. . .) and of the logical theory of sheaves" (p. 38),
and the mathematics. Badiou's notes say where that mathematics comes from.
He asks for "accessible expositions of the theory of complete Ω-sets"
(p. 538) and names the founding article, Fourman and Scott's "Sheaves and
Logic" of 1979 (p. 539).

Two of his notions matter for what follows. A **territory** of a degree `p`
is "every subset of T of which p is the envelope" (p. 294): a family of
smaller degrees that together make up `p`. And the gluing theorem of
Section 7 glues compatible elements over a territory.

**What the claim requires.** A *Grothendieck topos* is a category
equivalent to the category of sheaves of sets on a small *site*: a small
category together with a rule (a Grothendieck topology) saying which
families of arrows count as *covers*. So p. 295 bundles three claims:
(a) there is a site, presumably built from `T`; (b) each object gives a
sheaf on it, functorially (the "transcendental functor"); and (c) the
category of the world's objects is equivalent to the category of all
sheaves on that site.

### 11.2 Four readings, four verdicts (Finding 11)

The sentence can be read in four ways, and each is now settled by a theorem
(`WorldTopos.lean`). Reading A is the sentence's own wording. Readings B1
to B3 take the world to be the category whose objects are Badiou's objects
and whose arrows are his Book IV relations, which is how one naturally
reads it once Book IV has supplied arrows between objects.

| Reading of p. 295 | Objects | Arrows | Verdict | Lean |
|---|---|---|---|---|
| A. The text's wording: "the category of all the sheaves … towards all the objects" | The sheaves of atoms of objects | All morphisms of sheaves | **A topos**: it is all of `Sh(T)` | `atomSheaves_isGrothendieckTopos` |
| B1. Objects and relations, with the postulate as existence (as p. 251 requires) | Materialist `T`-sets | Relations, as functions | **Not a topos**, for any `T` | `LitWorld.not_isGrothendieckTopos` |
| B2. Objects and relations, with the postulate as uniqueness (the "single a" of p. 250) | Strictly materialist `T`-sets | Relations, as functions | **A topos** | `StrictWorld.isGrothendieckTopos` |
| B3. Objects and relations up to atoms (either reading of the postulate) | Materialist `T`-sets | Relations, identified when they agree up to atoms | **A topos**, equivalent to sheaves on `T` | `world_isGrothendieckTopos`, `World.equivSheaf` |

**Reading A: the text's wording.** Badiou's category has *sheaves* as its
objects. Since `F_A` itself is not a sheaf (Finding 2), take for each
object its sheaf of atoms (Section 8). `AtomSheaves T` is the category of
these sheaves with all sheaf morphisms between them. Every sheaf on `T` is
isomorphic to one of them (Section 11.3), so this category is all of
`Sh(T)` and is a topos. On this reading the sentence is **true as
written**, after the repair of the scholium: the sheaves have to be sheaves
of atoms, not of elements.

**Reading B1: objects and relations, as defined.** `LitWorld T` is the
category of Badiou's objects with his relations as arrows, exactly as
defined. It has no initial object (`no_initial_object`, `Topos.lean`), and
every topos has one, so for every transcendental it is not a Grothendieck
topos. The argument is short. By the postulate, every object `I` has an
inexistent element `z`. Let `B` be `I` with one extra inexistent point `∗`
added (`withInexistent`); it still satisfies the postulate. The inclusion of
`I` into `B` is a relation, and so is the map that agrees with it except
that it sends `z` to `∗`. Both inexistents prescribe the same null atom, so
no condition on relations can tell the two maps apart, yet they are
different functions. An initial object must have exactly one arrow into
anything, and Badiou's objects always contain an inexistent that can be
duplicated without leaving a trace in appearing. This is the amphiboly
again, at the level of arrows.

**Reading B2: the strict postulate.** `StrictWorld T` has as objects the
`T`-sets in which every atom is prescribed by exactly one element, with
relations as arrows and no identification. Here "appear identical" and "are
identical" coincide (`strict_injective`), and every sheaf is still realized
inside this category (`FrameSheaf.strict`, Section 11.3). So
`StrictWorld T` is equivalent to `Sh(T)`. This is precisely the classical
theorem Badiou cites. In Fourman and Scott's theory, Badiou's atoms are
called *singletons* (Ax. α.1 and α.2 are their two axioms), and an Ω-set
is *complete* when every singleton is represented by exactly one element.
The strict postulate is completeness, word for word, and the central
theorem of "the theory of complete Ω-sets" (p. 538) is that complete Ω-sets
form a category equivalent to sheaves on Ω. `StrictWorld.isGrothendieckTopos`
is that theorem, proved for Badiou's own definitions with his relations as
arrows.

**Reading B3: up to atoms.** Keep the postulate as existence, as p. 251
insists, but count two relations as the same arrow when they send each
element to elements that appear absolutely identical (`Relation.Equiv`).
The category is then a topos, and it is equivalent to the category of
reading A.

**Badiou's own note on p. 548.** Discussing an objection about the
postulate, Badiou writes that "the more arcane aspects of this affair
involve the existence of an isomorphism between the universe (the topos, in
effect) of sets indexed with no regard for the postulate of materialism and
the universe (the topos) of the sets indexed with the postulate of
materialism" (p. 548). Here he calls the universe of objects "the topos"
and states the Fourman–Scott fact that imposing the postulate does not
change it. He adds that "the clue to this isomorphism is contained in the
above tactic" (p. 548), meaning his reply to the Kronecker objection, the
passage from a pure set `A` to its canonical classical exposition `A*`
(Section 10.2). `IndexedTopos.lean` proves the note itself.

- `IndexedSet T` is the universe of sets indexed on `T` "with no regard for
  the postulate". Its arrows are morphisms of atom sheaves, since Book IV
  relations cannot serve here (P.8 needs the postulate). For Ω-sets these
  arrows amount to Fourman and Scott's functional relations. This universe
  is the topos of sheaves on `T` (`IndexedSet.equivSheaf`,
  `IndexedSet.isGrothendieckTopos`).
- **`World.equivIndexed`**: forgetting the postulate is an equivalence of
  categories between `World T` and `IndexedSet T`. That is Badiou's
  "isomorphism" in the right sense: the two universes do not have the same
  objects, but every indexed set is isomorphic, in the topos, to a
  materialist one, and the arrows correspond.
- **The clue is the tactic.** Adding one inexistent element to *any*
  indexed set gives an isomorphic object of the topos
  (`IndexedSet.withInexistentIso`), and `A*` is exactly `A` plus one
  inexistent, the empty set (`IndexedSet.star_eq_withInexistent`). So the
  Kronecker `A`, which fails the postulate, and `A*`, which satisfies even
  its strict form (`kronecker_star`), are isomorphic in the topos
  (`IndexedSet.kroneckerIso`). The tactic changes the presentation of the
  object, not the object.

**Verdict.** An earlier version of this paper took reading B1 and counted
Finding 11 as a false statement. The fidelity audit pointed out that p. 295
speaks of sheaves, not relations, and `WorldTopos.lean` now settles every
reading. Finding 11 is therefore classified as **true on the text's
wording, given the repair of Finding 2**. For objects with relations it is
false under the existence reading of the postulate (B1) and true under the
strict reading (B2) or up to atoms (B3). The split between B1 and B2 is
decided by the inconsistency between pp. 250 and 251 (Finding 4).

### 11.3 The proof

**The site: Badiou's territories are the canonical topology.**
`FrameSite.lean` turns `T` into a site. The transcendental becomes a
category whose arrows `q ⟶ p` are the inequalities `q ≤ p`. A family of
degrees below `p`, closed downward, **covers** `p` when its envelope is
`p`, that is, exactly when it is a territory of `p` (`frameTopology`,
`mem_frameTopology`, `generate_mem_frameTopology`). The three axioms of a
Grothendieck topology are checked. And this topology **is** the canonical
topology of `T` (`frameTopology_eq_canonical`), the largest one for which
every representable presheaf is a sheaf. A frame carries many Grothendieck
topologies, so one might think Badiou's choice of territories as covers is
a choice. It is not: the territories are the topology the transcendental
carries by itself, determined by its order alone. The word "site" in "a
world, as a site of being-there" can be taken in the technical sense of
Grothendieck's school, and the site is canonical.

**The functor: an object goes to its sheaf of atoms.**
`Appearing.atomSheaf` is the sheaf of atoms of extent `p` of an object, as
an object of Mathlib's category of sheaves. Restriction is localization
(`α ↦ α ∩ q`) and gluing is the pointwise envelope; no postulate is needed
(Finding 8). `World.toSheaf` is the repaired transcendental functor. It
sends a relation `ρ` to the sheaf morphism "send the atom of `a` to the atom
of `ρ(a)`" (`Relation.sheafHom`), and preserves identities and composition
(`sheafHom_idRel`, `sheafHom_comp`). This rests on the elementary results of
`Repair.lean`: relations respect "prescribes the same atom", a consequence
of P.8 (`atom_congr`), and induce maps of atoms preserving extent and
localization (`toAtomMap`, `toAtomMap_comp`).

**The equivalence.** `World T` is the category of materialist objects over
`T`, with relations identified up to atoms. **`World.equivSheaf`** is an
equivalence between `World T` and Mathlib's `Sheaf (frameTopology T)`. Its
three parts are:

- *faithful* (`Relation.equiv_of_sheafHom_eq`): two relations that give the
  same sheaf morphism agree up to atoms;
- *full* (`Relation.exists_sheafHom_eq`, built on `AtomMap.toRelation` of
  `Repair.lean`): every morphism of atom sheaves comes from a relation,
  obtained by choosing, for each element, an element that prescribes the
  image atom, which the postulate of the target provides;
- *essentially surjective* (`World.ofSheaf`, `World.ofSheafIso`, built on
  `Completion.lean`): every sheaf `F` on `T` is isomorphic to the sheaf of
  atoms of an object. The object's elements are all local sections `(p, s)`
  of `F`, and the identity of two sections is the largest degree on which
  they agree (`FrameSheaf.toAppearing`, satisfying Ax. Id.1–2), so its
  existence function is the degree of the section (`E_eq`). **The postulate
  holds for this object** (`FrameSheaf.materialist`): every atom is
  prescribed by a section, obtained by *gluing* the restrictions of the
  sections the atom touches. This is the precise sense in which "every atom
  is real" *is* the sheaf gluing condition. Its atoms correspond naturally to
  the sections of `F` (`toSec_injective`, `toSec_surjective`). It even
  satisfies the **strict** postulate (`FrameSheaf.strict`): two sections
  that prescribe the same atom have the same degree and the same
  restrictions, hence are equal. That is what makes reading B2 work.

Hence `world_isGrothendieckTopos` and `world_equiv_canonical`: a world up to
atoms is a Grothendieck topos, on the canonical site of its transcendental.
`IsGrothendieckTopos` is defined in the repository, since Mathlib has sites
and sheaves but no name for the predicate: a category is one when it is
equivalent to the sheaves on some small site. Two consequences are drawn in
Lean to show that the topos structure is really there.
`World.isInitialPt`: the world has an initial object, the one-element object
whose only element does not exist. This is exactly what reading B1 lacks;
it reappears once relations are taken up to atoms.
`World.hasSubobjectClassifier`: the world has an object of truth values,
transported along the equivalence from Mathlib's sheaf categories.

### 11.4 What it means

**On its own wording the claim is right, and the mathematics behind it is
exactly the mathematics Badiou cites.** The topos claim is not a loose
analogy. Read as the text states it, as a category of sheaves, it is true
once the sheaves are sheaves of atoms. Read as a claim about objects and
relations, it is the Fourman–Scott theorem, with the postulate of
materialism as its completeness hypothesis.

**For objects and relations, the text is inconsistent at exactly the point
that decides the question.** With the "single a" of p. 250, objects with
relations form a topos. With the correction of p. 251, which Badiou's
philosophy of appearing requires, they do not. Badiou cannot have both a
topos of objects and relations and the freedom of two beings to appear as
one, unless he takes arrows up to atoms or, as p. 295 literally does,
passes to the sheaves.

**The repair uses Badiou's own principle.** The identification that
restores the topos is "two relations are the same arrow when they send each
element to elements that appear identical". That is Badiou's maxim on
p. 251: "'Atom' is a concept of objectivity, hence of appearing, and its
laws of difference are not the same as those of ontological difference."
The topos is the place where "appear identical" legitimately becomes "are
identical", either by fiat (the strict postulate) or by quotient (the world
up to atoms). Section 16 returns to this.

**The site is canonical.** Badiou's territories are not one choice among
many: they are the canonical topology of the transcendental. The "site of
being-there" is the transcendental itself, with the covers its own order
determines.

**Retroaction, in a stronger form than Badiou claims.** Badiou wants the
functor to guarantee "the intelligibility of reascending from the
transcendental synthesis in appearing back to the real synthesis in
multiple-being" (p. 289). The equivalence gives more. Not only can each
object's appearing be traced back to its elements: *every* coherent
structure of appearing, every sheaf on `T`, is the appearing of some object,
and that object can be chosen to satisfy the strict postulate. The postulate
says that every "one" in appearing has a being behind it; the completion
theorem says that for every consistent structure of appearing one can
always find beings to put behind it. The price is that the topos sees
beings only up to isomorphism: it cannot tell an object from the object
obtained by merging elements that appear identical. What the topos knows of
a world is its appearing.

**The postulate is invisible to the topos.** Since forgetting the
postulate is an equivalence (`World.equivIndexed`), imposing it changes
nothing that the topos can see: every indexed set already has a
materialist representative, obtained by adding the elements its atoms call
for. Being materialist is not even invariant under isomorphism in the
topos, since the Kronecker `A` and `A*` are isomorphic there and only one
of them is materialist. So the postulate is not a restriction on what can
appear in a world. It is a requirement on how a world's objects are
presented, that every atom of appearing be carried by an element: a thesis
about the being behind appearing, which the structure of appearing alone
cannot detect. This sharpens the claim of Section 18 that the postulate is a
completeness axiom.

**The world's empty object is an inexistent, not the empty set.** The
initial object of the world up to atoms is a single element that does not
exist. The empty set is not an object at all, since nothing prescribes its
null atom. So in the topos that a world is, "nothing" is represented by a
single inexistent, which fits Book IV's thesis that every object has a
proper inexistent.

**What topos theory adds.** Since a world up to atoms is the topos of
sheaves on the frame `T`, its object of truth values is the sheaf
`p ↦ {q | q ≤ p}`: the transcendental, appearing as an object. That is the
precise sense in which the transcendental is "the logic" of a world, and it
is now proved (Section 11.5). The points of the topos are exactly Book VI's points,
and this *is* formalized (Section 13.5): Badiou's atonic worlds are toposes
without points, and the explicit atonic world, the regular degrees of the
binary tree, is the textbook example of such a topos, sheaves on an atomless
complete Boolean algebra.

### 11.5 The world's object of truth values is its transcendental

**What Badiou says.** Book II, Section 4 opens with a thesis about logic
itself: "for a given world, logic in its usual sense—that is the formal
calculus of propositions and predicates—receives its truth-values and the
meaning of its operators from the transcendental of that world alone"
(p. 173), and "There is no logic but the logics of worlds" (p. 173). A true
statement gets the value `M`, a false one `µ`, and the degrees in between
are intermediate values (p. 176); "the connector 'and' is represented by the
conjunction, the existential quantifier by the envelope …, negation by the
reverse, implication by dependence" (p. 175). Badiou calls this a
"semi-formal exposition" (p. 175), and in the notes he names the
mathematics behind it, the theory of Ω-sets, where Ω is a complete Heyting
algebra measuring degrees of equality: "I transcribe Ω into T (for
transcendental)" (p. 537).

**The question.** A topos has its own logic, with a definite home: the
*subobject classifier* `Ω`. A subobject `F ⊆ G` is a predicate on `G`, and
it corresponds to exactly one map `χ_F : G → Ω`, where `χ_F(x)` is the truth
value of "`x` belongs to `F`". Since a world is a topos, the thesis of
p. 173 becomes a precise question: is the `Ω` of a world's topos its
transcendental? This is not true by definition. Mathlib builds `Ω` for any
site out of *closed sieves*, and its construction never mentions the
degrees of `T`.

**What the formalization confirms** (`TruthValues.lean`).

- *The transcendental is a sheaf* (`transcendentalSheaf`): over a degree
  `p`, its sections are the degrees `q ≤ p`, and restriction to `r` is
  `q ↦ q ∩ r`. Locality and gluing both come from Badiou's distributivity
  axiom (p. 167).
- *Closed sieves are degrees* (`closedSieveEquiv`): for the topology of
  territories, a closed sieve on `p` is exactly the set of all degrees below
  some `q ≤ p`. The key step uses distributivity again: if `r ≤ ΣS`, then
  `r = Σ{r ∩ s | s ∈ S}`, so `r` is covered by members of `S`
  (`mem_iff_of_isClosed`).
- *Mathlib's `Ω` is the transcendental* (`transcendentalIso`, `omegaIso`),
  and Mathlib's `truth` picks, over each `p`, the degree `p` itself
  (`truth_comp_omegaIso`): **truth is the maximum**, taken locally.
- *The transcendental classifies subobjects* (`transcendentalClassifier`),
  and its characteristic maps mean what p. 176 says. `χ_F(x)` is the
  **largest degree to which `x` belongs to `F`** (`le_χ_iff`); it is the
  maximum exactly when `x` lies in `F` (`χ_eq_top_iff`); and the truth value
  of an intersection is the conjunction of the truth values (`χ_inter`):
  **"and" is conjunction**.
- *Global truth values are the degrees of `T`* (`globalTruthValues`,
  `subobjectTerminalEquiv`).

**The object of truth values, in Badiou's own terms.** Turned back into an
object of the world (`World.truthValues`, `World.truthClassifier`), the
object of truth values has as elements the pairs `(p, q)` with `q ≤ p`, the
degree `q` taken in the region `p`. Its existence is `p`
(`transcendentalSheaf_E`), and its identity is

  `Id((p, q), (p', q')) = p ∩ p' ∩ (q ⇒ q') ∩ (q' ⇒ q)`

(`transcendentalSheaf_Id`): two truth values are identical on their common
region, and there exactly as far as each depends on the other. Between the
maximally existing truth values `(M, q)`, one for each degree, identity is
plain mutual dependence (`maximalTruthValues`, `Id_maximalTruthValues`). The
obvious simpler candidate, `T` itself with identity given by mutual
dependence, satisfies Badiou's axioms for identity but **fails the postulate
of materialism** as soon as `T` has two degrees
(`dependenceAppearing_not_materialist`): the null atom is prescribed by
nothing, because nothing in `(T, ⇔)` inexists.

**What it means.** The thesis of p. 173 is true, in the strongest sense
topos theory gives it: inside the topos that a world is, logic receives its
truth values from the transcendental alone, "true" is the maximum and "and"
is conjunction. Badiou's transcription "Ω into T" is exact twice over. On
p. 537, Ω is the algebra of Fourman and Scott's Ω-sets, which measures
equality; in topos theory, Ω is the object of truth values. For sheaves on
a frame the two coincide, so the algebra Badiou uses to measure identity is
also the algebra in which the world's logic takes its values. He claims only
the first sense and gets the second for free. Three further points follow.
Dependence (p. 171) does double duty: it is implication in the logic and,
taken both ways, identity among truth values. The postulate of materialism
forces the object of truth values to contain partial and inexistent truth
values, such as `(µ, µ)`, which is Book IV's thesis that every object has
an inexistent, holding for the object of truth values itself. And a
statement about an apparent can be at most as true as the apparent exists,
since `χ_F(x)` always lies below the existence of `x`. The naive rules of
p. 176 assign `M` to a true `P(a)` without mentioning the existence of `a`;
the formal theory makes the bound explicit, in agreement with Badiou's own
Ax. α.2 (p. 249).

**All four connectives** (`WorldLogic.lean`). Badiou justifies each
assignment of p. 175 in turn: "(transcendental) dependence interprets
(logical) implication" (p. 177), negation is interpreted "using the reverse
of the value of P(a)" (p. 177), and "the value of 'P(a) or P(b)' is
Σ{p, q}" (p. 178). Inside the topos, a property of the elements of an object
`G` is a subobject of `G`, and the connectives are operations on subobjects,
defined by pullbacks, images and universal properties that never mention
the transcendental. The table of p. 175 therefore becomes a precise claim:
the characteristic map `χ` turns the categorical connectives into
conjunction, union, dependence and reverse. It does.

- *Subobjects are ordered exactly like their truth maps*
  (`subobjectOrderIso`): `A ⊆ B` holds exactly when `χ_A(x) ≤ χ_B(x)` for
  every element `x`. The truth maps on `G` form a Heyting algebra
  (`TruthMap`). Conjunction and union are computed degree by degree
  (`inf_val`, `sup_val`); dependence and reverse are computed **inside the
  region of the element**, `(φ(x) ⇒ ψ(x)) ∩ p` and `¬φ(x) ∩ p` for an
  element existing to degree `p` (`himp_val`, `compl_val`).
- Since each connective is determined by the order, everything follows: the
  intersection of subobjects has the conjunction of the truth values
  (`chiMap_inf`), the union has their union (`chiMap_sup`), the implication
  of subobjects, the largest subobject whose meet with `A` lies in `B`, has
  the dependence (`le_subobjectHImp_iff`, `chiMap_subobjectHImp`), and the
  negation, the largest subobject disjoint from `A`, has the reverse
  (`le_subobjectCompl_iff`, `chiMap_subobjectCompl`). `connectives_val`
  collects the four rules.
- **At an inexistent, truth and falsity coincide** (`chiMap_val_of_bot`):
  if `x` inexists, every subobject gives it the value `µ`, so every
  statement about it and its negation both have the value `µ`, which in its
  region is both the minimum and the maximum.
- **Classical worlds are exactly the Boolean toposes**
  (`excludedMiddle_iff`): `A ∪ ¬A = G` holds for every subobject of every
  object exactly when `p ∪ ¬p = M` for every degree. This is Badiou's remark
  that "the equation p ∪ ¬ p = M is not a transcendental law. … This is
  only the case for classical worlds" (p. 178), now a theorem in both
  directions. Even in a classical world, "`P(x)` or not `P(x)`" has the
  value `p` for an element existing to degree `p`, not `M`
  (`excludedMiddle_val`).

**What the connectives add.** The table of p. 175 is right, with one
precision: implication and negation are taken inside the region where the
element exists. For an element that exists maximally this is exactly
Badiou's rule. For one that exists only to degree `p`, "true" means `p`.
Badiou's rules on pp. 176–178 assign values in all of `T` to statements
about an apparent `a` without mentioning how far `a` exists, and the topos
refines them by measuring truth relative to existence. Ex falso is an
example: if `P(a) = µ`, Badiou's rule gives "`P(a)` implies `Q(a)`" the
value `M` (p. 177), while the world's own logic gives it `Ea`, the most
that anything can be true of `a`. The case of the inexistent is the
sharpest. Under the rules of p. 177, if every `P(a)` has value `µ`, every
negative statement "not `P(a)`" comes out maximally true. In the world's own
logic, every statement about an inexistent and its negation both take the
value `µ`. This gives a precise sense to the nullity of the inexistent of
Book IV: in the logic of the world nothing at all can be said of it, neither
its properties nor their negations.

The quantifiers are treated next.

### 11.6 The quantifiers (Finding 40)

**What Badiou says.** On p. 175 Badiou says that "the existential quantifier
[is represented] by the envelope (in its complete sense)", and promises a
universal quantifier that "can be deduced from originary transcendental
operations". A predicate `P` evaluated at the constants of the language, the
names of what appears in the world, gives a set of values, "let's call it
A_P" (p. 178). Then:

> "We will therefore pose that the value of 'there exists an x such that
> P(x)' is ΣA_P." (p. 179)

For "for all", he forms the largest lower bound `ΠA` of a set of degrees,
the *counter-envelope* (p. 180), and concludes: "We can therefore argue
that the truth-value of ∀x P(x) is set by ΠA_P" (p. 181). His justification
uses the autumn world: if `P(a) = µ` for a single constant, then `ΠA_P = µ`,
because "a single case (here named by the constant a, the ivy) counts as an
objection to the universal totalization" (p. 181). He calls this treatment
"still a very informal fashion" (p. 179).

**The question.** Inside a topos the quantifiers are defined without
mentioning degrees, as adjoints (Lawvere's "quantifiers are adjoints").
Pulling a property back along a map `f : G → H` gives a property of `G`.
Then `∃_f A` is the *smallest* property of `H` whose pullback contains `A`,
and `∀_f A` is the *largest* property of `H` whose pullback is contained in
`A`. Taking `H` to be the terminal object, these are "some `x` satisfies
`A`" and "every `x` satisfies `A`", and their values are degrees of `T`
(Section 11.5). So pp. 179 and 181 become two precise claims.

**What the formalization shows** (`WorldQuantifiers.lean`).

- *Both quantifiers exist along any map, with explicit formulas.*
  Substitution is pullback of subobjects (`chiMap_pullback`). Its left
  adjoint (`existsMap_le_iff`) takes the envelope of the values over the
  preimage, and it is exactly Mathlib's image of subobjects
  (`chiMap_exists`). Its right adjoint (`le_forallMap_iff`,
  `le_subobjectForall_iff`) takes the counter-envelope of `s ⇒ φ(x)` over the
  preimage, where `s` is the degree over which `x` lives. This covers the
  projections of products, from which nested quantifiers over relations are
  built (pp. 181–182).
- *Properties, in Badiou's own terms* (`propertyEquiv`). For an object that
  obeys the postulate of materialism, the properties (maps to the object of
  truth values) are exactly the assignments `a ↦ P(a)` with
  **`P(a) ≤ Ea`** and **`P(a) ∩ Id(a, b) ≤ P(b)`**: a property cannot be
  truer of `a` than `a` exists, and it cannot tell apart elements that are
  identical, to the degree that they are identical (`eltVal_inf_Id`).
  Badiou does not state these conditions on p. 178; the topos forces them,
  and under the postulate nothing else is forced.
- **"There exists" checks out.** "There exists an `x` such that `P(x)`" has
  the value `Σ_a P(a)` (`existsGlobal_property`). This is p. 179 exactly.
- **"For all" does not.** "For every `x`, `P(x)`" has the value
  `Π_a (Ea ⇒ P(a))` (`forallGlobal_property`): every element has the
  property *to the extent that it exists*. Badiou's counter-envelope
  `Π_a P(a)` is `µ` for **every** property of every object
  (`iInf_property_eq_bot`). The reason is the proper inexistent, which the
  postulate puts into every object: `P(Ø_A) ≤ EØ_A = µ`, so by Badiou's own
  argument on p. 181 the inexistent is "a single case [that] counts as an
  objection to the universal totalization", whatever the property. Even
  "everything exists" would come out absolutely false, while in the topos
  it has the value `M` (`forallGlobal_existence`).

**Finding 40: the universal quantifier of p. 181 omits existence.** The
formula `ΠA_P` is correct when every constant exists absolutely, since
`M ⇒ q = q`, and that is the situation of every example in Book II: the
hills, the motorcycle and the ivy all appear in the autumn world with full
intensity. But once Book III gives elements degrees of existence and puts
an inexistent into every object, the formula makes every universal
statement about every object absolutely false. (If only the absolutely
existing elements are named as constants, `ΠA_P` is an upper bound for the
right value, not the value.) The repair is small and standard. It is the
universal quantifier of Scott's logic of partial elements for Ω-sets, and
it uses only Badiou's own operations, dependence (p. 177) and the
counter-envelope (p. 180). So the claim of p. 175, that "for all" can be
deduced from the originary operations, survives. Only the formula of p. 181
needs the existence of each element written into it.

**What it means.** All of first-order logic now has its value in the
transcendental, and one pattern runs through it. Three of the six logical
operations are exactly Badiou's: "and", "or" and "there exists". The other
three are his operations *taken within existence*: implication and negation
are cut to the region where the element exists (Section 11.5), and "for
all" weighs each element by its existence. At absolutely existing elements
the difference disappears, which is why Book II's examples never show it.
At the inexistent it is total. Under Badiou's literal rules, "not `P(Ø_A)`"
is absolutely true for every `P`, and `Ø_A` refutes every universal
statement about its object. In the world's own logic the inexistent
satisfies every universal statement vacuously, since its term is
`µ ⇒ µ = M`: what does not appear in a world cannot object to a universal
judgment about that world. Nothing in Badiou's account gives the
inexistent the role of universal counterexample; in Book V it is something
else entirely, the point at which an event changes the logic of an object.
And the condition `P(a) ∩ Id(a, b) ≤ P(b)` is the formal content of the
idea that identity in a world is identity of appearing: no property can
distinguish what appears identical.

### 11.7 Formulas: relations and nested quantifiers

**What Badiou says.** After the two quantifiers, Badiou turns to relations:
"It is possible to give a value to this type of statement in a
transcendental on the basis of constants" (p. 181). The general case is
"replete with extraordinarily bothersome subtleties of notation" (p. 182),
and he warns: "if you try to establish the protocol of evaluation for
formulas of the type 'for all x's, there exists y such that for all z's we
have ℜ(x, y, z)', that is (∀x)(∃y)(∀z) [ℜ(x, y, z)], you need to be very
careful! … But it can be done" (p. 182). The aim is "to bring formal logic
back to its true essence: a transcendental algebra" (p. 182).

**What the formalization shows** (`WorldFormulas.lean`). Every first-order
formula with relation symbols of any arity (`Formula`) gets a meaning in the
topos: a formula with `n` free variables means a subobject of the `n`-fold
product of the object (`tupleSheaf`, a categorical product by
`tupleSheafIsLimit`), built only from the topos, with atomic formulas by
pullback, connectives as in Section 11.5 and quantifiers as in Section 11.6
(`sem`). Its truth value at a tuple is computed clause by clause
(`force`, `chiMap_sem_val`), and this is the standard Kripke–Joyal forcing
of a sheaf topos. Each quantifier step evaluates the rest of the formula at
the *restriction* of the tuple to a smaller degree, which is Badiou's
localization `a ⌠ p` (p. 253).

For an object that obeys the postulate, the values at tuples of elements
`w` follow a protocol in Badiou's own operations, where `E(w)` is the
conjunction of the existences of the elements of `w` (`eval`,
`force_eltTuple`):

| Formula | Value at `w` |
|---|---|
| `ℜ(…)` | `ℜ(…) ∩ E(w)` |
| `φ ∧ ψ`, `φ ∨ ψ` | `φ ∩ ψ`, `φ ∪ ψ` |
| `φ → ψ`, `¬φ` | `(φ ⇒ ψ) ∩ E(w)`, `¬φ ∩ E(w)` |
| `∃x φ` | `Σ_a φ(a, w)` |
| `∀x φ` | `E(w) ∩ Π_a (Ea ⇒ φ(a, w))` |

A sentence is evaluated at the empty tuple, whose existence is `M`
(`sentence_val`). Badiou's own example comes out, in every object that obeys
the postulate, as

  `(∀x)(∃y)(∀z) ℜ(x, y, z) = Π_a (Ea ⇒ Σ_b (Ea ∩ Eb ∩ Π_c (Ec ⇒ ℜ(a, b, c))))`

(`eval_example`). So "it can be done" checks out, and more than that: the
protocol is not a choice. The topos fixes the meaning of every formula, and
that meaning is computed by Badiou's own operations on the values of the
relations at the elements. A world's first-order logic really is "a
transcendental algebra". The "bothersome subtleties of notation" disappear
once variables are handled systematically; the real subtlety, the thing one
must be "very careful" about, is existence, which enters at three places:
implication, negation and "for all".

**The literal clauses get existence backwards** (an extension of
Finding 40). Read Badiou's clauses with no existence terms at all, so that
"for all" is the plain counter-envelope, `→` plain dependence and `¬` the
plain reverse (`evalLiteral`). Take the property "`x` exists", whose value
at `a` is `Ea` (`relVal_of_top`). Then, in every object that obeys the
postulate:

| Sentence | In the topos | Read literally |
|---|---|---|
| "Everything exists", `∀x E(x)` | `M` (`eval_everythingExists`) | `µ` (`evalLiteral_everythingExists`) |
| "Something does not exist", `∃x ¬E(x)` | `µ` (`eval_somethingInexists`) | `M` (`evalLiteral_somethingInexists`) |

Both come out exactly reversed, and in both cases the proper inexistent
decides it: it is the counterexample to the first and the witness of the
second.

**What it means.** The world's logic cannot say that there is an
inexistent. Existential quantification counts each element only to the
degree that it exists, so an element that does not exist counts for
nothing, and "something does not exist" has the value `µ` in every world.
The inexistent is still an element of the underlying multiple; its being is
a fact about the set, not something the world's logic can assert. This is
Badiou's own distinction. Existence "is not a category of being (of
mathematics), it is a category of appearing (of logic)" (p. 208), and the
proper inexistent is "in the world a being whose being is attested, but
whose existence is not" (p. 343). The literal clauses would make the logic
of a world assert, with maximal truth, that something does not exist, which
conflates being and existence, exactly what Badiou says must not be done.
On this point the topos is more faithful to Badiou than his own clauses. (That the protocol needs no postulate of materialism at all is Finding 66, Section 15.7.)
And "everything exists" is maximally true, as it should be in a logic of
appearing, where to be counted at all is to exist to some degree.

### 11.8 Equality (Finding 48)

**What Badiou says.** The whole Greater Logic starts from a degree of
identity. The function of appearing is "a function Id(x, y)—to be read as
'degree of identity of x and y'—which to every pair {x, y} of elements of A
makes correspond an element p of T" (p. 243). If `Id(x, y) = M` the two are
"absolutely identical"; if it is `µ` they are "absolutely non-identical, or
absolutely different" (p. 244). He refuses reflexivity on purpose: "The
axiom of rigid (or reflexive) identity would be written as follows:
Id (x, x) = M", and this "is certainly true if one wishes to speak of the
identity 'in itself' of the pure multiple x. But we are concerned with the
appearing of x in the world m" (pp. 244–245). Self-identity becomes
existence: "existence is the degree according to which it is identical to
itself to the extent that it appears in the world" (p. 246; also p. 208).

Three further passages matter here. Components must respect identity:
"Ax. α.1: α(x) ∩ Id(x, y) ≤ α(y)" (p. 248). Of an inexistent (`Ex = µ`) he
writes that "from the point of view of appearing x is absolutely
non-identical to itself", and corrects himself in the same sentence: it "is
not identical in it to anything (or rather, it does not let any identity to
another appear)" (p. 247). And the equality he works with is not identity
in being: "The equality a = b that we're dealing with is not the
ontological identity of the elements a and b considered in their pure
multiple-being. It is the identity in appearing, or the purely logical
identity, of the atoms a(x) and b(x) prescribed by the elements a and b"
(p. 259).

So Badiou calls `Id` a degree of identity and calls the equality of
appearing a "logical identity". The question the formalization can answer
is whether these are just names, or whether `Id` really is the equality of
the world's logic.

**What the formalization shows** (`WorldEquality.lean`). A topos has its own
equality, which owes nothing to Badiou: the diagonal `G → G × G`,
`x ↦ (x, x)`, read as a subobject of `G × G` (`eqSubobject`). Its meaning
is "agree": a pair of sections over `p` is equal after restriction to `r`
exactly when the two sections restrict to the same section over `r`
(`le_chiMap_eq_iff`). The main theorem (`chiMap_eq_eltTuple`) is that, for
any two elements `a, b` of any `T`-set,

> the truth value of `a = b` in the topos of the world is `Id(a, b)`.

No postulate is needed. So when a relation symbol of the formulas of
Section 11.7 is interpreted as equality, it takes the value `Id`
(`relVal_of_eq`), and every statement about equality in the world's logic
becomes a statement about `Id`. The consequences:

| Statement | Value, or when it holds | Lean |
|---|---|---|
| `a = a` | `Ea` | `eval_selfEq` |
| `∃y (y = a)` | `Ea` | `eval_existsEq` |
| `a = b` has its largest possible value `Ea ∩ Eb` | iff `a ‡ b`, compatibility (p. 255) | `compat_iff_chiMap_eq` |
| `a = b` has both values `Ea` and `Eb` | iff `a` and `b` prescribe the same atom (P.2, p. 252) | `atomOf_eq_iff_chiMap_eq` |
| any formula `φ`: `φ(w) ∩ Id(w, w') = φ(w') ∩ Id(w, w')` | graded Leibniz law | `eval_inf_IdTuple` |
| any `φ(x)`: `φ(x) ∩ Id(x, y) ≤ φ(y)` | Ax. α.1 (p. 248) for every formula | `eval_isComponent` |
| `Id(w, w') = M` | then `φ(w) = φ(w')` for every formula `φ` | `eval_eq_of_IdTuple_eq_top` |

Here `Id(w, w')` for tuples is the conjunction `Π_i Id(w_i, w'_i)`. The
first four rows hold for every `T`-set; the last three are stated for the
protocol values of Section 11.7 and use the postulate of materialism to
identify those with the topos values (`force_eltTuple`).

The same file closes a loose end of Section 11.5. The bijection between
the subobjects of `1` (the global truth values) and the degrees of `T` is
an order isomorphism (`subobjectTerminalOrderIso`): one global truth value
entails another exactly when its degree is smaller.

**What checks out.** `Id` is the degree of identity in the strongest sense
available: it is the truth value of `a = b` in the world's own logic, the
logic the topos fixes without any input from Badiou. His p. 259 contrast
between "the ontological identity of the elements" and "the purely logical
identity" is exactly the contrast between equality of elements in the set
`A` and equality in the topos. Two elements distinct in being can be equal
in the world's logic with value `M`.

Existence as self-identity checks out (pp. 208, 246): `a = a` has the value
`Ea`. Existence is not even a primitive of the world's logic; it is
definable as `∃y (y = a)`.

Refusing reflexivity is consistent with a law of identity. `Id(a, a) = M`
fails for any element that does not exist absolutely, as Badiou wants
(p. 244), but the sentence `∀x (x = x)` has the value `M`
(`eval_lawOfIdentity`), because the world's "for all" counts each element
only as far as it exists (Section 11.6). The law holds of what appears,
and each instance `a = a` holds exactly as far as `a` appears.

Ax. α.1 extends to the whole logic. Badiou imposes
`α(x) ∩ Id(x, y) ≤ α(y)` on components by hand (p. 248). In the topos it is
a theorem for every formula, in any number of variables: whatever the
world's logic can say about `w`, it says about `w'` to the extent that the
two are identical. So every formula with one free variable defines a
phenomenal component, and elements that are absolutely identical in the
world cannot be told apart by anything the world's logic can express. This
is Badiou's indiscernibility "from the standpoint of appearing" (p. 224),
now for the whole logic rather than for one degree at a time.

Compatibility and P.2 get logical readings: `a ‡ b` says that `a = b` holds
wherever both exist, and `a` and `b` prescribe the same atom exactly when
`a = b` holds wherever either exists.

**What fails, and why (Finding 48).** The gloss on p. 247 does not check out
as first written. If "absolutely non-identical to itself" means that
`¬(x = x)` has the value `M`, as Badiou's clause for negation gives it (the
reverse of `µ` is `M`), then his clauses, read literally as in Section
11.7, make every world assert the opposite of the law of identity:

| Sentence | In the topos | Read literally |
|---|---|---|
| "Everything is identical to itself", `∀x (x = x)` | `M` (`eval_lawOfIdentity`) | `µ` (`evalLiteral_lawOfIdentity`) |
| "Something is not identical to itself", `∃x ¬(x = x)` | `µ` (`eval_someNonSelfIdentical`) | `M` (`evalLiteral_someNonSelfIdentical`) |

The literal values hold in every object that obeys the postulate, because
every such object has an inexistent (p. 323), and the inexistent is the
counterexample to the first sentence and the witness of the second. In the
topos both come out the other way. At an inexistent `z`, both `z = z` and
`¬(z = z)` have the value `µ`, because negation is cut down to existence
(Section 11.5). Badiou's self-correction in the same sentence, "(or rather,
it does not let any identity to another appear)", is exactly what the topos
says: nothing about the inexistent appears, neither its identity nor its
non-identity. This is the same mechanism as Finding 40 and the reversal
table of Section 11.7: an element that does not exist is treated by the
literal clauses as a full participant in the logic, and by the topos as
counting for nothing. The finding is a wording slip that Badiou corrects in
the same breath, but the first wording is the one his formal clauses
support.

**What it means.** The logic of a world is a logic with graded equality, of
the kind studied by Fourman and Scott and in Scott's work on identity and
existence in intuitionistic logic:
equality is a truth value, `a = a` measures existence, and symmetry,
transitivity and substitution of equals hold without reflexivity. Badiou's
two axioms for `Id` (p. 244) are exactly the laws of such an equality, and
his definition of existence is its existence predicate. He arrived at the
standard notion from the philosophical side, by asking what identity can
mean for something that appears to a degree.

The sharpest consequence is the separation of being and appearing Badiou
insists on. Identity in being is extensional: a single element in one multiple
and not the other makes them "absolutely distinct" (p. 155). The world's logic does not
see that identity at all. It sees only `Id`, and what has `Id = M` is, for
that logic, one and the same thing. This is also why the amphiboly of
Section 16 is so easy to commit and so consequential: the logic of a world
cannot distinguish "appear identical" from "are identical", so every slide
from one to the other is a step outside that logic, into the set theory
underneath.

### 11.9 Relations between objects (Finding 49)

**What Badiou says.** Relations come after objects and are ruled by them. In
the conceptual exposition, "a relation is a connection between objective
multiplicities—a function—that creates nothing in the register of
intensities of existence, or in that of atomic localizations, which is not
already prescribed by the regime of appearance of these multiplicities"
(p. 301), and "a relation creates nothing, neither in the order of
existence, nor in that of localization" (p. 327). In the formal exposition
the conservation comes first: "a functional connection between objects is
identifiable as a relation only to the extent that it 'conserves' the
principal transcendental particularities of these objects, in particular
the degrees of existence and the localizations … There is a resistance of
matter" (p. 336). For the connection itself "it is simplest to use the old
concept of function" (p. 337), and the definition is:

> "A 'relation' from an object (A, α) to an object (B, β) is a function ρ of
> set A towards set B which satisfies, for every a ∈ A: Eρ(a) = Ea,
> ρ(a ⌠ p) = ρ(a) ⌠ p" (p. 337)

His summary of a world repeats it (p. 339), and one consequence he draws is
that "every relation conserves inexistence" (p. 342).

A relation is thus defined in two registers at once. The function `ρ` is a
map between the underlying sets, a piece of ontology; its two conditions are
measured in the transcendental, the register of appearing. Section 10
checked the consequences of this definition. The question here is a
different one: can the world's own logic see relations? Is a relation
something a world can state about two of its objects, in its own language
and with its own degrees of truth?

Topos theory has a standard candidate. In a topos, a map from `A` to `B` is
the same thing as a *functional relation*: a subobject `R` of `A × B` for
which the internal logic validates "every `x` has an image",
`(∀x : A)(∃y : B) R(x, y)`, and "the image is unique",
`(∀x)(∀y)(∀y') (R(x, y) ∧ R(x, y') ⇒ y = y')`. For `T`-sets this is how
Fourman and Scott define maps in the first place. Stating the two sentences
needs variables ranging over two different objects, which the formulas of
Section 11.7 did not have.

**Formulas over several objects** (`WorldSorts.lean`). A world has many
objects, so its logic is many-sorted: each variable has a sort, and each
sort names an object. The product of the objects named by a list of sorts
is built as a sheaf of tuples of sections and proved to be the categorical
product (`ctxSheaf`, `ctxSheafIsLimit`). Formulas (`Formula`) have free
variables of given sorts, every quantifier binds a variable of a stated
sort, and a relation symbol has fixed argument sorts, checked by a proof
term, so one symbol can occur at several places, as in
`R(x, y) ∧ R(x, y')`. Meaning in the topos (`sem`), Kripke–Joyal forcing
(`chiMap_sem_val`) and Badiou's protocol with existence written in
(`force_eltTuple`, `sentence_val`) work exactly as in Section 11.7, each
quantifier ranging over the elements of its own object.

**Predicates on a product** (`WorldRelations.lean`). Call a subobject of a
product of objects a predicate. Every predicate respects identity in every
argument, `R(w) ∩ Id(w, w') = R(w') ∩ Id(w, w')` (`tupleVal_inf_IdTuple`;
for pairs `relVal_inf_Id_left`, `relVal_inf_Id_right`), with no postulate.
When the objects obey the postulate, predicates correspond one to one with
the assignments of a degree `P(w)` to each tuple of elements such that
`P(w) ≤ E(w)` and `P(w) ∩ Id(w, w') ≤ P(w')` (`predicateEquiv`,
`subobjectPredicateEquiv`). For one object this is the description of
properties in Section 11.6; here it holds for any number of variables over
any objects. Equality on `B` is the diagonal (`eqSorted`), and the degree of
`b = b'` is `β(b, b')` (`chiMap_eqSorted_pair`), as in Section 11.8.

**Every relation is total and functional.** The graph of a relation `ρ`
gives the pair `(a, b)` the degree `β(ρ(a), b)`, how far `b` is identical to
the image of `a` (`graphSubobject`, `graphSubobject_eltTuple`). It is a
predicate: it is bounded by existence because `Eρ(a) = Ea`, and it respects
identity because of P.8, "a relation does not create difference" (p. 337),
which uses the postulate on `A` (Section 10.4). It is total with the value
`M` (`graph_total`): the witness for `a` is `ρ(a)` itself, related to `a` to
the degree `Eρ(a) = Ea`. And it is functional with the value `M`
(`graph_functional`), by the symmetry and transitivity of `β` alone.

**Every total functional predicate is a relation**
(`exists_relation_of_functional`). Let `B` obey the postulate. If a predicate
`R ⊆ A × B` is total and functional, both with the value `M`, there is a
relation `ρ` from `A` to `B` in the sense of p. 337 with
`R(a, b) = β(ρ(a), b)` for all `a, b`. No postulate is needed on `A`. The
proof shows where each of Badiou's conditions comes from.

1. Fix `a`. The degrees `b ↦ R(a, b)` form a component of `B`: Ax. α.1
   holds because every predicate respects identity, and Ax. α.2,
   `R(a, b) ∩ R(a, b') ≤ β(b, b')`, is exactly functionality. So it is an
   atom of `B`.
2. The postulate makes this atom real: some element, call it `ρ(a)`, has
   `β(ρ(a), b) = R(a, b)` for all `b`. This is the only use of the
   postulate, and the only place a function on elements appears.
3. `Eρ(a)` is the extent of that atom, `Σ_b R(a, b)`. Totality gives
   `Ea ≤ Σ_b R(a, b)`, and every predicate is bounded by existence, so
   `Eρ(a) = Ea`.
4. Conservation of localization, `ρ(a ⌠ p) = ρ(a) ⌠ p`, follows because `R`
   respects identity in its first argument. Nothing more is needed.

**The correspondence.** When `A` and `B` obey the postulate, a subobject of
`A × B` is the graph of a relation iff "it is total" and "it is functional"
both have the value `M` (`functional_iff_graph`), and two relations have the
same graph iff they agree up to atoms, that is, `ρ(a)` and `ρ'(a)` prescribe
the same atom for every `a` (`graphSubobject_eq_iff`, with `Relation.Equiv`
from `Repair.lean`). So **relations taken up to atoms correspond one to one
with the total functional predicates on `A × B`.** When every object of the
world obeys the postulate, the same holds with "has the value `M`" replaced
by "is valid in the topos" (`functional_iff_graph_sem`, `sem_eq_top_iff`).

| Statement | Value | Lean |
|---|---|---|
| `(∀x : A)(∃y : B) R(x, y)` | `Π_a (Ea ⇒ Σ_b R(a, b))` | `eval_totality` |
| `(∀x)(∀y)(∀y') (R(x, y) ∧ R(x, y') ⇒ y = y')` | `Π_{a,b,b'} (R(a, b) ∩ R(a, b') ⇒ β(b, b'))` | `eval_functionality` |
| `b = b'` (the diagonal) | `β(b, b')` | `chiMap_eqSorted_pair` |
| `(a, b)` in the graph of `ρ` | `β(ρ(a), b)` | `graphSubobject_eltTuple` |
| totality with the literal "for all" of p. 181 | `µ`, for every predicate | `literal_totality` |

**The postulate on `B` cannot be dropped** (`materialism_needed`). Let `A`
be the one-point object whose element inexists (`point`, from `Strict.lean`)
and `B` the one-point `T`-set whose element exists absolutely (`fullPoint`).
`B` is not an object: its atom with constant value `µ` is not real
(`fullPoint_not_materialist`). Every predicate on `A × B` is total and
functional with the value `M`, because the only `a` has `Ea = µ` and nothing
is asked of it. But there is no relation from `A` to `B` at all, since
`Eρ(a) = Ea` would force `M = µ`.

**What checks out (Finding 49).** Badiou's definition is the right one. For
objects that obey the postulate, his relations are exactly the maps the
world's logic itself recognizes: the predicates it counts, with the value
`M`, as assigning to each element of `A` exactly one element of `B`. This is
a second, independent confirmation of the repaired topos claim. `Repair.lean`
showed that relations up to atoms are the morphisms of the sheaves of atoms
(Sections 8 and 11.3); here they are the functional relations of the
internal logic, the other standard description of the morphisms of a topos.
The two routes agree.

The two conditions acquire a logical meaning. Conservation of existence,
`Eρ(a) = Ea`, is totality: the world's "every `x` has an image" counts each
`x` as far as it exists (Section 11.6), and the image must exist exactly as
much. Conservation of localization is not a separate requirement on the
logical side at all; it is automatic for anything the world can state,
because every predicate respects identity (Section 11.8). What the word
"function" contributes is uniqueness, and uniqueness is Ax. α.2 for the
degrees `R(a, -)`.

**What the world cannot see, and what it needs.** "The old concept of
function" is more than the world can see. Badiou takes `ρ` to be a
set-theoretic function on the underlying multiples, but the world sees it
only up to atoms: two functions that send each `a` to elements prescribing
the same atom have the same graph and are the same relation for the world's
logic. This is the quotient that was needed to repair the topos claim
(Section 8), and the amphiboly of Section 16 once more: the function lives
in being, its graph in appearing. Badiou's phrase that a relation "creates
nothing" (p. 301) says the relation is fixed by what appears; the theorem
says it is fixed by its graph, a purely logical datum.

The "resistance of matter" (p. 336) is the postulate on `B`. Going back from
the logical datum to a function on elements uses the postulate exactly once:
each atom `R(a, -)` of `B` must be prescribed by an element. Without it the
world's logic has functional predicates that no function carries, as the
counterexample shows. The counterexample is also an instance of p. 342,
"every relation conserves inexistence": a relation must send the inexistent
of `A` to an inexistent of `B`, and a `T`-set with no inexistent cannot
receive it. The world's logic asks nothing of the inexistent; the function
must still put it somewhere.

Read literally, Badiou's quantifier clause cannot express totality at all.
With the counter-envelope for "for all" (p. 181, Section 11.6), "every `x`
has an image" gets the value `Π_a Σ_b R(a, b)`, which is `µ` for every
predicate on every object that obeys the postulate, because the inexistent
of `A` is related to nothing to a positive degree (`literal_totality`). Even
the graph of the identity relation would not be total. This is Finding 40
again, now at the level of maps.

**What it means.** Badiou subordinates relations to objects, following
Leibniz, whom he quotes: "neither substance nor accident can enter a monad
from without" (p. 327). The theorem gives the subordination a precise
logical form. A relation adds nothing to the two objects it connects: it is
a two-place predicate over them, of the kind the world's logic can already
form, which that logic judges to be total and single-valued. Everything
about a relation that matters in the world is in its graph, and the graph is
a truth value for each pair.

The dependence runs one way, and the postulate marks its direction. From
relations to predicates needs only P.8, a consequence of Badiou's two
conditions. From predicates to relations needs the postulate on the target,
because a predicate gives, for each `a`, an atom of `B`, a way of appearing,
and only the postulate guarantees that every way of appearing is the
appearing of some element. In this sense the postulate is what lets the
logic of a world be carried by its multiples: every map the world's logic
can describe is realized by a function on elements.

The logic also suggests a notion Badiou does not use. Functionality has a
degree, `Π_{a,b,b'} (R(a, b) ∩ R(a, b') ⇒ β(b, b'))`, and so does totality.
A predicate can be a function to some degree, or total only on a region of
the transcendental. This has not been developed, but it would give graded or
partial relations between objects in a world.

With this section the internal logic of a world is complete: truth values
and connectives (11.5), quantifiers (11.6), formulas (11.7), equality
(11.8), and formulas and maps over several objects (11.9), all computed by
Badiou's own operations with existence written in.

---

## 12. The four forms of change (Book V)

### 12.1 What Badiou says

Books II–IV describe a world as a stable system of appearing, in which every
variation is already measured by the transcendental. Book V asks how such a
world can *really* change, and begins by saying that neither of the two
discourses built so far can say it:

> "To put it bluntly: the thinking of change or of singularity is neither
> ontological nor transcendental." (p. 357)

Being is "absolutely immobile, in conformity with Parmenides' potent
original intuition" (p. 357), and appearing absorbs every variation into
its own rules. Badiou calls that absorbed variation *modification*:

> "We will call 'modification' the rule-governed appearing of intensive
> variations which a transcendental authorizes in the world of which it is
> the transcendental." (p. 359)

Real change therefore needs "an exception both to the axioms of the multiple
and to the transcendental constitution of objects and relations" (p. 360).
Badiou's candidate is the **site**, a multiple that, for an instant, figures
among its own elements and so falls under its own indexing:

> "In what concerns the thinking of its pure being, a site is simply a
> multiple to which it happens that it is an element of itself." (p. 366)

His running examples are 18 March 1871, the day the people of Paris stopped
the army from seizing the National Guard's cannons, which became the first
day of the Paris Commune, and the love of Julie and Saint-Preux in
Rousseau's *The New Heloise*. "March 18" names a day and, at the same time,
the new political capacity that the day itself brings forth.

The site is only the ontological half. How much change it produces depends
on how intensely it exists and what it makes exist. Badiou grades it in
three steps (pp. 372–377, formally pp. 391–394):

- A **fact** is a site whose existence is not maximal: "We will call fact a
  site whose intensity of existence is not maximal" (p. 372).
- A **singularity** is a site that exists maximally, `EA = M` (p. 372).
- A singularity is **strong**, an **event**, when its consequences also
  exist maximally, as measured by its effect on the object's proper
  inexistent `Ø_A`. For the Commune, this is the workers, politically
  nothing on 17 March and governing Paris on the 19th:

> "We will say that this site is a 'strong singularity' or an 'event' if the
> value of the entailment of the (nil) value of its proper inexistent by the
> (maximal) value of the site is itself maximal." (p. 377)

Formally, using Book II's dependence `p ⇒ q`:

> "we call event the appearance/disappearance of the site A provided that
> this site is a singularity, that is EA = M, which really affects the proper
> inexistent of the object, that is (EA ⇒ EØA) = M." (p. 394)

The inexistent then comes to exist absolutely ("We have been nought, we
shall be all", p. 394). Since every object must still have a proper
inexistent, Badiou concludes that something else must die:

> "it is necessary that another element of A, whose value of existence was
> p, with p ≠ µ, comes to occupy the position of the inexistent." (p. 395)

"The opening of a space of creation requires destruction" (p. 396). He
collects everything in a *Table of the forms of change* (p. 395):

| Change | Is A a site? | `EA` | `EA ⇒ EØA` |
|--------|--------------|------|-------------|
| Modification | no | not evaluated | no value |
| Fact | yes | `p < M` | `¬p` |
| Weak singularity | yes | `M` | `µ` |
| Strong singularity (event) | yes | `M` | `M` (subversion of the rule) |

Badiou also warns that the formal exposition of Book V has a different
status from that of Books II–IV. It is "a kind of recapitulation, or
non-interpretable summary, of the conceptual exposition" (p. 390), not a
deductive theory. That makes it all the more interesting to see which of its
claims turn out to be theorems.

### 12.2 What the formalization confirms

**The site cannot be formalized literally, as Badiou says.**
`BookV/Site.lean` works in Mathlib's `ZFSet`. `no_site`: no set belongs to
itself, which is Badiou's own point, "The notation A ∈ A is that of an
ontological (mathematical) impossibility" (p. 391). `no_evental_multiple`:
the matheme of the event from *Being and Event*, `e = {x ∈ X} ∪ {e}`, has no
solution in ZF. `site_not_stable`: the only way to put `A` among its own
elements is to pass to the new set `A ∪ {A}`, which is never `A`, a precise
version of "Self-belonging annuls itself as soon as it is forced" (p. 391).
In the rest of the formalization a site is an object with a designated
element `s` that plays the role of `A` among its own elements. Every formula
of Book V is about the single degree `EA = Id(s, s)`, so nothing is lost.

**The table, inside one world.** `BookV/Change.lean` defines consequence
(`conseq x y := Ex ⇒ Ey`, p. 370), real affection
(`ReallyAffects x y :↔ (Ex ⇒ Ey) = M`, p. 392), modification, fact,
singularity and strong singularity, and checks every line of the table.

- `reallyAffects_iff`: real affection is just `Ex ≤ Ey`.
- `registersModification_of_E_ne_top`: an element that does not exist
  maximally registers a modification with everything, the formal content of
  "modification = objectivation" (p. 391).
- `sublationValue_eq_compl`: for the inexistent, `EA ⇒ EØA = ¬EA`. The rows
  of the table are instances: `table_fact` gives `¬p`, `table_singularity`
  gives `µ`.
- `fact_affects_iff`: a fact of degree `p` really affects exactly the
  elements with `Ex ≥ p` ("a simple fact only really affects those beings
  whose intensity of existence is superior to its own", p. 392).
- `singularity_affects_iff`: a singularity really affects exactly the
  elements that exist maximally (p. 393).

**The event as a passage between two indexings.** `BookV/Event.lean` makes
explicit a second state of the world. A `Change` consists of two indexings
of the same multiple on the same transcendental, `before` (the world at the
flash of the site) and `after` (once the site has vanished), the site `s`,
and the inexistent `Ø` of `before`. The sublation equation compares the
site's existence at the flash with the inexistent's existence afterwards:
`E_before(s) ⇒ E_after(Ø) = M`. With this reading:

- `IsEvent.absolutizes`, `isEvent_iff`: an event is exactly a singularity
  after which the inexistent exists maximally, "the existential
  absolutization of the inexistent" (p. 394);
- `IsEvent.exists_new_inexistent`: if the world after the event obeys the
  postulate, some *other* element is now inexistent, "there where existence
  now stands, the inexistent must return" (p. 378);
- `IsEvent.destruction`: if, in addition, `Ø` was the *only* inexistent
  before, some element dies: it passes from existence `p ≠ µ` to `µ`.
  `IsEvent.not_enrichment` restates this as "creation requires destruction";
- `Swap.isEvent`: events exist. With `A = {Ø, s}` over `{0, 1}`, take `s`
  existing and `Ø` inexistent before, and the reverse after. Both indexings
  satisfy the postulate and the change is an event.

### 12.3 What fails, and why

**Finding 12: inside one world, every singularity is weak (confirmed, and
acknowledged by Badiou).** Badiou defines
a weak singularity as one "that leaves unchanged the logical law
'(EA ⇒ Ex) = M if and only if Ex = M'" (p. 393). `singularity_affects_iff`
shows that *every* singularity satisfies this law, because it is a law of
Heyting algebras. And `no_strong_singularity` shows that a strong singularity
inside one indexing forces `M = µ`, so there is none in any nontrivial world
(`not_isStrongSingularity`). Badiou knows this:

> "If A is a singularity—and not just a fact—the equation is also formally
> impossible. But in this case, it may be that the existential power of the
> singularity subverts the regime of the possible." (p. 393)

But the table presents the strong singularity as a fourth row on a par with
the others, and the formal exposition never writes down the second state of
the world that the "subversion" requires. Section 12.2 supplies it. Badiou's
own text supports this reading. In Book VII he writes: "Before (A, Id) comes
to be as a site, that is 'before' the event, we have Eε = µ … What happens
when, under the effect of the site, Eε = M?" (p. 484). That is a passage
between two indexings (**Remark R5**). So Finding 12 is a confirmation of
something Badiou says, together with the observation that his formulas do
not yet say it.

**Finding 13: a fact must have nonzero existence (an omitted clause, supplied
by the argument).** A fact is defined by `EA = p` with `p ≠ M` (p. 392).
That allows `p = µ`, and then `EA ⇒ EØA = µ ⇒ µ = M`: a nil "fact" sublates
the inexistent (`nil_site_sublates`). Badiou's own argument excludes the
case: he derives `EA = µ` and rejects it, "This means that A inexists and
that, contrary to the hypothesis (existence of a site), there was no
subversive appearance" (p. 393). So `EA ≠ µ` is part of what he means by a
site, and only the formal definition of a fact omits it.
`fact_not_sublates` proves his claim with the clause, `µ < p < M`.

**Finding 14: the third column separates facts from singularities only in
Boolean worlds.** In a Boolean transcendental, `¬p ≠ µ` whenever `p ≠ M`, so
the value `EA ⇒ EØA` distinguishes a fact from a singularity. In a linearly
ordered transcendental such as `[0, 1]`, every nonzero degree has reverse
`µ` (`compl_eq_bot_of_ne_bot`), so a fact and a weak singularity have the
same value (`table_fact_linear`). The classification then rests entirely on
`EA`. This is not an error, but the table suggests that its last column adds
information it does not add in general.

**Finding 15: destruction needs a unique inexistent, which Book IV does not
supply.** The argument on p. 395 assumes that `Ø_A` was the only element of
existence `µ` before the event. Finding 9 shows there can be several, and
then the event need not destroy anything. `NoDeath` checks the example:
`A = {Ø, Ø', s}`, where before the event `Ø` and `Ø'` both inexist
(transcendentally identical, ontologically distinct), and after it `Ø` and
`s` exist while `Ø'` inexists. Both indexings satisfy the postulate and the
change is an event, yet `no_death` shows that no element passes from
positive existence to `µ`. The element that "comes to occupy the position of
the inexistent" already inexisted.

Under the literal reading of the postulate (Section 17.2) the inexistent is
unique, and `IsEvent.destruction_of_strict` confirms that destruction is
then a theorem. So Finding 15 joins the pattern of Section 17: the strict
reading rescues the uniqueness-dependent claim, at the price of
contradicting p. 251.

**Finding 16: what dies can be the site itself.** Even with a unique
inexistent, the formalism forces only *some* death, and in `Swap` the only
element that dies is the site (`only_site_dies`). That fits Badiou's remark
that the event "consumes its own power in this existential
transfiguration" (p. 378), but not his examples of destruction, which strike
something else: "the political subordination of the workers and the people"
(p. 379). `IsEvent.destruction_beyond_site` gives the premise that makes the
stronger claim true: if the site keeps some existence after the event, what
dies is neither the site nor the inexistent. Both indexings of `Swap` satisfy
the strict postulate (`Swap.before_strict`, `Swap.after_strict`), so this
finding does not depend on how the postulate is read.

### 12.4 Beyond Badiou's table: partial sublation and recasting

**Partial sublation.** In the two-indexing reading nothing forces the
inexistent to jump all the way from `µ` to `M`. `BookV/Graded.lean` measures
how far it rises, the *degree of sublation* `E_after(Ø)`.

- `sublationValue_of_singularity`: for a singularity, `EA ⇒ EØA` *is* the
  degree of sublation; events are the singularities of maximal degree
  (`isEvent_iff_degree`). Badiou's weak/strong split is a coarsening of a
  scale.
- `partialSublation_iff`: a change satisfies the sublation equation and
  raises the inexistent to degree `d` exactly when `d` is at least the
  existence of the site; the value grows as the inexistent rises and shrinks
  as the site grows more intense (`sublationValue_mono`,
  `sublationValue_anti`).
- `PartialExample`: over the four-degree Boolean transcendental
  `P({0, 1})`, a fact of intermediate degree `p` raises a unique inexistent
  to exactly `p`, with both indexings materialist. Badiou excludes such
  partial sublation only by stipulating that a fact "behaves like a
  modification" (p. 393).

**Recasting the transcendental.** The formal exposition's last section is
titled "Destruction and recasting of the transcendental" (p. 394), and the
conceptual exposition ends with the Internationale's "The earth shall rise on
new foundations" (p. 380). `BookV/Recast.lean` lets the transcendental
itself change along a map `f : T → T'` that conserves conjunction and
envelope, the kind of map Book VI uses for points.

- The results of 12.2 carry over (`Recast.IsEvent.absolutizes`,
  `Recast.IsEvent.destruction`); the fixed-transcendental case is the
  identity recasting (`ofChange`).
- **A pure recasting is never an event** (`pure_not_event`): if the new
  indexing is the old one carried along `f`, the inexistent stays at
  `f(µ) = µ`. Changing the scale of the world is not enough; the object must
  be re-indexed.
- **A point can turn a fact into a singularity** (`point_singularity`), but
  the recast change is still not an event (`point_not_event`).

### 12.5 What it means

Badiou's description of Book V's formalism is accurate: it is a summary
rather than a theory. Read as a passage between two states of a world, the
summary becomes a small theory with real theorems: the absolutization of the
inexistent, the return of the inexistent elsewhere, and, given a unique
inexistent, the necessity of destruction.

The philosophical cost falls on the last of these. "Creation requires
destruction" is one of the book's most quoted theses, and Badiou presents it
as a structural necessity. The formalization shows it depends on exactly the
uniqueness that Book IV cannot provide. If appearing contains several
beings at the zero point of existence, an event can raise one of them to
full existence and leave the others where they were: nothing need die. And
even when something must die, it may be only the site, the event's own
vanishing support. The strong claim, that an event must destroy some
existing order, needs a premise about the world that Badiou does not state.

The partial-sublation and recasting results point to a finer theory than
the four-row table. Changes can be graded by a pair of degrees, the
intensity of the site and the height to which the inexistent rises, with the
event as one corner. And a "decision" (a point, Book VI) can raise a fact to
a singularity but cannot by itself make an event, because the inexistent
rises only when the object is re-indexed. Both observations fit Badiou's
prose better than his table does.

---

## 13. Points (Book VI)

### 13.1 What Badiou says

A world's transcendental is a field of nuances. A **point** is the moment
when that field is forced into a yes-or-no:

> "a point is the crystallization of the infinite in the figure—which
> Kierkegaard called 'the Alternative'—of the 'either/or', what can also be
> called a choice or a decision." (p. 400)

> "Deciding always means filtering the infinite through the Two." (p. 437)

Formally the Two is `{0, 1}`, "the transcendental of ontology". A point must
respect the structure of the world it decides, so it conserves conjunction
and envelope, and it must actually divide the world, so it takes both
values:

> "We call 'point' of T a surjective homomorphism of T on T0. Or: a point of
> T is a surjective ∩-Σ function of T on {0, 1} considered as a
> transcendental." (p. 439)

He then makes three claims.

1. **Points form a space.** For each degree `p`, its *positivation* `Pp` is
   the set of points sending `p` to 1. The interior of a set of points is
   the union of the positivations it contains, and this satisfies the four
   axioms of an interior, so "the logic of appearing is topological"
   (p. 441).
2. **Atonic worlds.** A world is *atonic* if its transcendental has no
   points: "Without a point there's no truth, nothing but objects, nothing
   but bodies and languages" (p. 420), the world of democratic materialism.
   The formal theorem (pp. 444–446) is that a classical transcendental with
   a point has an *isolate*, a degree with nothing between it and `µ`; so a
   classical world without isolates is atonic.
3. **Tensed worlds.** At the other extreme, "it is equally possible for a
   transcendental to have as many [isolates] as it has degrees. Such is the
   disposition of tensed worlds" (p. 422); formally, "a tensed world is a
   world which has as many points as there are degrees in its
   transcendental" (p. 446). His example is the power set `P(E)`, of which
   he says "we thus have as many points as there are elements of E"
   (p. 447).

### 13.2 What the formalization confirms

`BookVI/Points.lean` takes Lean's `Prop` as `{0, 1}`, with `∧` as
conjunction and `∃` as envelope.

- `Point` is Badiou's definition, literally. `equivFrameHom` shows his
  points are exactly the frame homomorphisms `T → {0, 1}`, the standard
  points of `T` regarded as a locale; surjectivity turns out to be automatic.
- Exercises 1–2 (p. 439): points conserve order (`Point.mono`), send `µ` to
  0 (`Point.not_bot`) and `M` to 1 (`Point.top`). Lemma 1 (p. 444):
  `φ(p) = 1` implies `φ(¬p) = 0` (`Point.not_compl`).
- The four interior axioms (`int1`–`int4`), and the stronger fact that `Int`
  is the interior operator of the topology whose open sets are exactly the
  positivations (`interior_eq_Int`), the topology Mathlib puts on the points
  of a locale.
- The atonic-world theorem, by Badiou's own route through his Lemmas 2–4
  (`lemma2`, `lemma3`, `lemma4`, `isolate_of_point`, `atonic_of_no_isolate`).
- Points are exactly the prime degrees (`pointEquivPrime`, Finding 71): the
  point of a prime `z` affirms a degree iff it is not below `z`, and `ΣE₀` of
  a point is prime; atonic worlds are the frames without primes.
- The converse, in *every* transcendental: an isolate `i` gives the point
  "`p` is above `i`" (`ofIsolate`). In a classical transcendental, points and
  isolates correspond exactly (`ofIsolate_zeroEnv`).

### 13.3 What fails, and why

**Finding 20: points do not conserve the reverse.** After Exercise 2 Badiou
adds that "by conserving the envelope, the conjunction and the minimum, a
surjective homomorphism conserves the reverse. Now, M is equal, by
definition, to ¬µ. Therefore, a surjective homomorphism conserves the
maximum" (pp. 439–440). The conclusion is true; the premise is not. In the
three-degree chain `µ < m < M`, the point "is the degree maximal?" sends `m`
to 0, so `¬φ(m) = 1` while `φ(¬m) = φ(µ) = 0`
(`Chain3.reverse_not_conserved`). Nothing later depends on the remark, and
the failure is narrower than it looks: the only instance Badiou uses,
`φ(¬µ) = ¬φ(µ)`, holds (`Point.map_compl_bot`), and so does one half of the
general claim, `φ(¬p) = 1 ⇒ φ(p) = 0` (`Point.compl_imp_not`).

**Finding 21: the proof of A-int3 skips its only real step.** Badiou
verifies `Int(A ∩ B) = Int(A) ∩ Int(B)` by saying that the positivations that
are parts of both `A` and `B` are those that belong to both interiors, and
"It immediately follows" (p. 443). That is not enough. A point in
`Int(A) ∩ Int(B)` lies in some `Pp ⊆ A` and some `Pq ⊆ B`, but neither need
lie inside `A ∩ B`. One needs a third positivation, `P(p ∩ q) = Pp ∩ Pq`,
which exists *because* points conserve conjunction (`pos_inf`).
`int3_needs_closure` shows that the same argument run on an arbitrary family
of sets fails. The theorem is true; the proof never uses what makes it true.

**Finding 22: a missing step in the atonic theorem.** Badiou's candidate
isolate is the reverse of the envelope of the degrees sent to 0. He shows
that nothing lies strictly between it and `µ`, but never checks that it
differs from `µ`. It does (`Point.zeroEnv_ne_top`); the step is filled in
`isolate_of_point`.

**Finding 23: Badiou's tensed world is not tensed.**

- **No transcendental has as many isolates as degrees**
  (`card_isolates_lt`). Distinct sets of isolates have distinct envelopes,
  so `κ` isolates force at least `2^κ` degrees, and `κ < 2^κ` by Cantor's
  theorem. The sentence on p. 422 describes something that cannot exist.
- **No finite transcendental is tensed** (`not_tensed_of_finite`), and **no
  classical one is** (`not_tensed_classical`). In particular `P(E)` is not
  tensed (`powerset_not_tensed`): it has exactly as many points as `E` has
  elements, as Badiou says (`powerset_points_injective`), but more degrees
  than that, by Cantor's theorem.
- **Tensed worlds do exist**: every infinite complete chain is tensed
  (`tensed_of_infinite_chain`). For each degree `a < M`, "is the intensity
  strictly above `a`?" is a point, and distinct thresholds give distinct
  points. The real interval `[0, 1]`, the most natural scale of intensities,
  is tensed.

**Finding 24: atonic worlds exist, but Badiou never exhibits one.** Book VI
asserts:

> "A world is said to be atonic when its transcendental is devoid of points.
> The existence of atonic worlds is both formally demonstrable and
> empirically corroborated." (p. 420)

The formal demonstration (pp. 444–446) proves only a conditional: a
classical transcendental *without isolates* is atonic. That establishes
nothing about existence unless some classical transcendental has no isolate,
and Badiou gives none. His classical examples are finite Boolean algebras and
power sets `P(E)`, and all of them have isolates (the singletons), so all of
them have points. The claim, which carries the weight of his account of
democratic materialism, rested on an object never shown.
`BookVI/Atonic.lean` supplies it.

- In any transcendental, the *regular* degrees (those with `¬¬p = p`) form a
  classical transcendental (`regularCBA`), the standard passage from an
  intuitionistic world to a classical one.
- If every nonzero degree splits into two disjoint nonzero degrees, the
  regular degrees have no isolate, hence no point (`regular_no_isolate`,
  `regular_atonic`).
- **The tree.** Take finite yes/no histories, ordered by extension, and as
  degrees the sets of histories closed under extension: the degree of a
  statement is the set of histories in which it has become settled. Every
  history continues in two incompatible ways (`ext_cons_disjoint`), so the
  regular degrees of the tree form a nontrivial classical world with no
  points at all (`Tree.World`, `Tree.nontrivial`, `Tree.atonic`).
- The converse holds in classical worlds: a classical world is atonic exactly
  when it has no isolate (`atonic_iff_no_isolate`). And "many worlds are
  neither atonic nor tensed" (p. 423) is easy: `P({0, 1})` has points and,
  like every classical world, is not tensed (`neither_atonic_nor_tensed`).

The witness is the algebra of Cohen forcing, the tool Badiou uses in *Being
and Event* (Meditations 33–36) to model the generic. The same object that
models the being of a truth in the first book is the world without truths in
the second.

The tree has a further lesson. Its own transcendental, all the lower sets
and not only the regular ones, is intuitionistic and **full of points**: each
history gives the point "is this settled along that history?", and distinct
histories give distinct points (`Tree.historyPoint`,
`historyPoint_injective`). `Tree.classicization_kills_points` states both
facts together. Atony here is not a property a world has on its own; it is
produced by the passage to double negation, which keeps only what nothing
incompatible can contradict, and in doing so erases every place where a
yes/no was actually decided.

**Finding 25: points summarize a world only if it has enough of them, and in
a classical world their space is trivial.** Badiou presents the points as the
world's topological summary: "points rather naturally provide something like
the topological summary of the transcendental. They space out the world"
(p. 416). A summary can lose information. If two different degrees are
affirmed by the same points, the space of points cannot tell them apart.
Locale theory calls a frame whose points separate all its degrees *spatial*,
or a frame with *enough points*, and Badiou never asks whether his worlds
have them. `BookVI/Spatial.lean` answers.

- A world has enough points exactly when, whenever `p ≰ q`, some point
  affirms `p` and denies `q` (`enoughPoints_iff`). Every complete chain has
  enough points (`chain_enoughPoints`), and so does the intuitionistic tree
  (`Tree.degrees_enoughPoints`). A nontrivial atonic world cannot even tell
  `M` from `µ` (`not_enoughPoints_of_atonic`). So classicization turns a
  perfectly summarized world into one summarized by nothing
  (`Tree.world_not_enoughPoints`).
- A classical world has enough points exactly when every nonzero degree lies
  above an isolate (`enoughPoints_iff_atomic`), and then it is isomorphic to
  the power set of its points (`classicalRepr`). Badiou's `P(E)` is the
  universal case (`powerset_enoughPoints`).
- **The point space of every classical world is discrete**: every set of
  points is a positivation (`pos_surjective`), so `Int(A) = A` for every `A`
  (`classical_Int_eq`). In the intuitionistic tree it is not
  (`Tree.Int_singleton_root`, `Tree.not_discrete`): a single history is
  never an interior point of its own singleton, because what holds at a
  history also holds at all its continuations.

Badiou values the topology of points because in it "the predicate 'being
in', in the sense of 'being there', is separate from the predicate 'being an
element of'" (p. 441). Finding 25 shows that in a classical world the two
predicates coincide. The topological reading of appearing has content only
in non-classical worlds, which fits Badiou's own remark that ontology, the
theory of pure being, is a classical world.

### 13.4 What it means

The theory of points is mathematically the soundest part of the book after
Book III: Badiou's points are the standard points of a locale, and his
topology is the standard one. The errors are local, and two of the three
proof gaps concern steps he calls immediate.

Finding 23 matters philosophically, because Badiou uses the atonic/tensed
spectrum to classify worlds by how much room they leave for decision.
Democratic materialism is figured as atonic, "nothing but bodies and
languages", and tension as its opposite. The formalization reverses one of
his associations. Classical (Boolean) worlds, which he takes as the paradigm
of a world rich in points, are never tensed, and in them decisions are at
most as plentiful as isolates. The worlds that *are* tensed are the infinite,
continuously graded scales, such as `[0, 1]`, in which every threshold is a
possible decision. A world of pure nuance, with no gaps, is the one in which
decision is everywhere possible.

Findings 24 and 25 add a second reversal. The atonic world, Badiou's image of
a world without truths, is obtained here from a world full of decisions by
imposing classical logic on it. And in classical worlds, where points do
summarize, the space they form is discrete, so the topology that was meant to
separate "being there" from "being an element" separates nothing. Points
have their full philosophical content only in intuitionistic worlds, the
worlds of nuance.

`BookVI/Bodies.lean` connects Books VI and VII: every Book VI point is a
point in Book VII's sense (`Point.toPointLike`), and Badiou's first condition
for a subjectivizable body, "the world must not be atonic" (p. 474), is a
theorem: in an atonic world no body treats any point
(`no_treatment_of_atonic`).

### 13.5 Points of a world are points of its topos

Book III ends with the claim that a world is a Grothendieck topos
(Section 11). Book VI then introduces points with no reference to that
claim, as a new primitive motivated by the image of decision. But topos
theory has its own notion of a point: a way of viewing every object of the
topos at a single "place", through its stalk there. For a topos of sheaves
on a site, the points are given by the site's *fiber functors*, functors
from the site to sets that respect finite conjunctions (their category of
elements is cofiltered) and turn every cover into a jointly surjective
family. Mathlib formalizes exactly this notion. So a world that is a topos
has two candidate notions of point, Badiou's and the topos's, and Badiou
never asks whether they agree.

They do (`ToposPoints.lean`). A point of the site of territories gives a
Badiou point, which affirms a degree `p` exactly when the fiber over `p` is
inhabited (`SitePoint.toPoint`). That this map preserves `∩` and `Σ` uses
exactly the two defining properties of a fiber functor: cofilteredness gives
conjunction, and joint surjectivity on a territory gives the envelope.
Conversely, a Badiou point gives a point of the site whose fiber over `p` is
a one-element set if `p` is affirmed and empty otherwise
(`SitePoint.ofPoint`), and the two constructions are inverse up to
isomorphism (`SitePoint.toPoint_ofPoint`, `SitePoint.fiber_subsingleton`,
`SitePoint.ofPointToPointIso`). So a world has points in Badiou's sense
exactly when its topos does (`SitePoint.isEmpty_iff`), and the topos has
*enough* points, a small family that detects isomorphisms of sheaves,
exactly when Badiou's points separate the degrees of the world, that is,
exactly when they "summarize" it in the sense of Finding 25
(`SitePoint.hasEnoughPoints_iff`).

Book VI's examples transfer. The explicit atonic world is a Grothendieck
topos with no points at all (`Tree.site_isEmpty_point`,
`Tree.world_not_hasEnoughPoints`). The intuitionistic tree world, of which
the atonic world is the classical shadow, gives a topos with enough points
(`Tree.degrees_hasEnoughPoints`), as does every complete chain of degrees,
such as `[0, 1]` (`chain_hasEnoughPoints`). A classical world gives a topos
with enough points exactly when it is atomic
(`classical_hasEnoughPoints_iff`).

**What it means.** Badiou had no freedom in defining points. Once a world is
a topos, its points in the sense of topos theory are exactly the surjective
`∩`-`Σ` maps to `{0, 1}`, so the "decision by 'yes' or 'no'" (p. 438) of
Book VI is what topos theory calls looking at the world through a single
stalk. The two halves of the book's topological apparatus, sheaves
(Book III) and points (Book VI), are one structure seen twice. And Badiou's
image of points as the world's "topological summary" is exact precisely
when the topos has enough points, the standard condition under which the
logic of a topos can be checked point by point, as in ordinary topology.

There is also an irony, which is an observation about the formal objects
rather than a claim Badiou makes. The standard topos without points is the
topos of sheaves on the Boolean algebra of Cohen forcing, which is the
mathematics of *Being and Event*, where it models the generic procedure of
a truth (Section 25). In the terms of *Logics of Worlds*, the world in which
forcing takes place is atonic: it offers no point to decide, so no body can
treat a point in it, although the first condition "for the existence of a
subjectivizable body" is that "the world must not be atonic" (p. 474).

---

## 14. Bodies and organs (Book VII)

### 14.1 What Badiou says

Book VII asks Badiou's guiding question, "What is a body?", "insofar as a
body is this very singular type of object suited to serve as a support for a
subjective formalism, and therefore to constitute, in a world, the agent of a
possible truth" (p. 451). The formal theory, "Or, We Know Why a Body Exists,
What It Can and Cannot Do" (p. 483), starts after an event. The site's
former proper inexistent `ε` now exists maximally, `Eε = M`, and an element
joins the new present by being as identical to `ε` as its own existence
allows:

> "We will therefore say that an x incorporates itself into the evental
> present if and only if Id(x, ε) = Ex. This means that Id(x, ε) is as large
> as possible." (p. 484)

The *body* `Cε` is the set of incorporated elements (p. 485). Badiou proves
that its elements are pairwise compatible, that it has a real synthesis by
P.7, and that this synthesis "is nothing other than the inexistent ε,
post-eventally brought to its maximal existence by the site" (p. 486). He
lists eight formulas, the last being:

> "8. It can be inferred from the statement 'x is an element of the body and
> x differs from the trace ε' that the degree of existence of x is strictly
> lesser than the maximum M." (p. 487)

Its meaning is that, apart from the trace of the event, the elements of a
new body "have yet to become" (p. 487).

A body *treats a point* when the part of it that affirms the point, other
than `ε` itself (its *efficacious part*), has an envelope of its own. If
that envelope is `ε`, the part is "dispersed or inorganic"; otherwise the
envelope is an **organ**:

> "We will instead call organ of the body Cε for the point φ the envelope εφ
> of the efficacious part Cεφ, to the extent that it is distinct from ε. Only
> if it possesses an organ for φ will we say that a body Cε treats the point
> φ." (p. 488)

On this distinction Badiou builds a classification of worlds and bodies
(atonic, stable, inconsequential, inactive, inorganic, p. 491) and his
answer to how truths are built: "the incorporation into the True is a
question of organization" (p. 40).

### 14.2 What the formalization confirms

`Body.lean` treats a point through the two properties Book VII uses (it is
monotone and sends `M` to 1).

- Incorporation is `x < ε` (`incorporated_iff_le`, formula 3).
- Body elements are pairwise compatible (`body_compat`, via P.5).
- `ε ∈ Cε`, and `ε` is an envelope of the body (`self_mem_body`,
  `self_isEnvelope_body`, formulas 6–7); `ε` affirms every point
  (`self_affirms`).
- The envelope of the efficacious part lies in the body
  (`envelope_mem_body`), affirms the point when the part is nonempty
  (`envelope_affirms`), and if distinct from `ε` belongs to the efficacious
  part (`organ_mem_efficacious`). This is "every organ is immanent to its
  own region of efficacy" (p. 489), and it is correct.

### 14.3 What fails, and why

**Finding 17: formula 8 is false.** Badiou's proof derives `x < ε` and
`ε < x`, then "by dint of anti-symmetry, allows us to conclude that x = ε"
(p. 486). But `<` is antisymmetric only up to prescribing the same atom
(Finding 6), as Badiou himself warned on p. 258.
`BodyCounterexample.formula8_false` uses the twins: with `ε = 0`, the
element `1` is in the body, differs from `ε`, and exists maximally. The true
statement is `body_max_atom`: such an element prescribes the same atom as
`ε`. Likewise "Sc … is nothing other than the inexistent ε" (p. 486) holds
only up to atoms (**Remark R6**).

Book VII assumes that the object "is a site, and more particularly an event"
(p. 484), and the twins are a bare object. The audit therefore rebuilt the
counterexample inside a genuine Book V event (`Audit.BodyEvent`). Its
before-state obeys even the *strict* postulate (`before_strict`), `ε` is the
former proper inexistent (`trace`), and formula 8 still fails
(`formula8_false_after_event`): the element absolutely identical to `ε`
after the event is the site itself. So Findings 17 and 18 need
indiscernible twins only *after* the event, and an event can create them.

**Finding 18: "organ" is not well defined.** The envelope of the
efficacious part is unique only up to atoms. In the twins with the identity
point, both `0 = ε` and `1 ≠ ε` are envelopes of the efficacious part `{1}`
(`organ_ill_defined`). By Badiou's definition, the body has an organ and
treats the point if we pick `1`, and is inorganic if we pick `0`. Since the
classification of p. 491 rests on this distinction, the gap matters.

**Repair.** Say the body treats the point when some envelope of the
efficacious part prescribes an atom different from `ε`'s (`TreatsPoint`).
Envelopes always prescribe the same atom (`envelope_atom_unique`), so "some"
and "every" agree (`treatsPoint_iff_forall`) and the notion is well defined.
In the twins the repaired verdict is that the point is *not* treated: the
would-be organ `1` is indistinguishable from `ε` in appearing. That matches
Badiou's intention that an organ must have, "in the singularity of its
connection to the point, the wherewithal to realize its own synthesis"
(p. 488).

*A correction to the repair.* As first stated, `TreatsPoint` holds
vacuously when the efficacious part is empty: any inexistent element is then
an envelope of the empty set and prescribes an atom different from `ε`'s
(`BookI.treatsPoint_vacuous`). Badiou's first case, "Only ε affirms the
point. The efficacious part Cεφ is empty; the point φ is not treated"
(p. 489), requires nonemptiness. `BookI.Treats` adds it, and Section 15 uses
that definition.

**Finding 19.** On p. 484 the inequality `Id(x, ε) ≤ Eε` is credited to P.2.
It is P.1.

### 14.4 What it means

The theory of the body is built entirely from Book III's atomic logic, and
it inherits that logic's one weak point. Formula 8 and the organ both rely on
picking out *the* element that a synthesis produces, and appearing only
determines that element up to indiscernibility. The repaired definition of
the organ is, we think, closer to what Badiou means than his own: an organ
is a *distinct unity in appearing*, not merely a distinct being. A body
whose "organ" is a perfect double of the event's trace has not organized
anything new; it has only duplicated the trace. That is what the repaired
definition says, and it is what Badiou's concept of the "inorganic" was
meant to capture.

### 14.5 The five conditions for a truth

**What Badiou says.** Book VII ends by asking how likely a truth is. "But
what are the chances, supposing an event, that a body arise, which is
capable of treating a point?" (p. 490). For a point to be treated, "the
following conditions must be fulfilled, in an order of decreasing
generality" (p. 491). In his words, slightly shortened:

1. "The transcendental of the world is such that there exist points." A
   world that fails this is **atonic** (Book VI).
2. "There must be an event." A world without one is **stable**.
3. "There must exist enough elements of the site which are incorporated
   into the evental present … in order for there to constitute itself—over
   and above ε itself—a coherent body." Otherwise the world is
   **inconsequential**.
4. "Given a point φ, there must exist elements x other than ε that decide
   φ." Otherwise it is **inactive**.
5. "The envelope of the efficacious part … must differ from ε." Otherwise
   it is **inorganic** for that point.

"This system of five conditions imposes very rigorous criteria. … This
elucidates why the creation of a truth … is rather rare" (p. 491). He then
argues, in two steps, that a truth is nonetheless never ruled out. First,
the elements of the efficacious part, all different from `ε`, "cannot have
the maximal degree of existence". Second, "Accordingly, their envelope is
not forced to have the maximum value M, which would dictate that it be
equal to ε." He concludes: "some truths are therefore always possible"
(p. 491).

**What the formalization confirms.** `BookI/Conditions.lean` states each
condition as a predicate on a Book V event and a Book VI point (`NotAtonic`,
`NotStable`, `Consequential`, `Active`, `Organic`), with "treating a point"
as in Section 15 (an organ up to atoms). Badiou's ordering is right. Each
condition implies the earlier ones: an organic world is active
(`organic_active`), an active one is consequential (`active_consequential`)
and is not atonic (`active_notAtonic`), and a consequential world has an
event (`consequential_event`). The chain is also strict: for each condition
there is a world in which all the earlier ones hold and that one fails.
Each uses the same simple event, `canonicalEvent T`, which exists over every
transcendental with more than one degree: the transcendental appears in
itself, and before the event `M` and `µ` are swapped, so that the element
`µ` is the site's inexistent and becomes maximal afterwards.

| Condition that fails | World | Lean |
|---|---|---|
| 1, atonic | The regular degrees of the binary tree (Section 13.3). It still has an event and a consequential body. | `Independence.fails_atonic` |
| 2, stable | The two-valued world, with a change that is not an event | `Independence.fails_stable` |
| 3, inconsequential | The two-valued world with an event: the body is `ε` and the dead | `Independence.fails_inconsequential` |
| 4, inactive | The chain `0 < 1 < 2` and the point "is the degree maximal?" | `Independence.fails_inactive` |
| 5, inorganic | `P({0, 1, 2})` and the point "contains 0" | `Independence.fails_inorganic` |
| none | The chain `0 < 1 < 2` and the point "at least 1" | `Independence.all_hold` |

So there really are five conditions, none of them redundant, in exactly the
order of generality Badiou gives, and all five can hold together.

**Finding 32: the body contains the dead.** If an element does not appear
at all, `Ex = µ`, then `Id(x, ε) = µ = Ex`, so by the definition of p. 484
it is incorporated (`inexistent_mem_body`). The dictionary's definition of
the body, "all the elements of a site which incorporate themselves to an
evental present" (p. 581), therefore always contains every inexistent
element, including whatever died in the event (Section 12). Condition 3,
read literally, would then hold in every world that has an inexistent
besides `ε`, which is almost every world. Badiou plainly means something
else: an *existing* element besides `ε` that has joined the body. We define
condition 3 that way, and record the reading in Section 17.1. The same
distinction returns in the Conclusion, where Badiou asks that one become
"an active element of this body" (p. 508): the dead are incorporated, but
they never act.

**Finding 33: the argument for the possibility of an organ fails at both
steps.**

- *The first step* ("cannot have the maximal degree of existence") is
  formula 8 again, and it is false in general for the same reason
  (Finding 17): an element that appears identical to `ε` without being `ε`
  exists maximally and is incorporated (`p491_first_step_false`). It is
  true under the strict postulate.
- *The second step* fails even under the strict postulate. A supremum of
  degrees that are each below `M` can still be `M`. In the Boolean world
  `P({0, 1, 2})` with the point "contains 0", the efficacious part contains
  elements of degree `{0, 1}` and `{0, 2}`. Neither is maximal, but their
  union is everything, so every envelope of the efficacious part exists
  maximally and is identical to `ε` (`p491_second_step_false`). Nothing
  about non-maximal parts prevents a maximal whole.

The second step is a plain order-theoretic slip, and it matters: it is the
only argument Badiou gives that truths are always possible.

**Finding 34: "some truths are … always possible" is false.** With the
argument gone, the claim can be tested directly, and it fails. Under the
strict postulate, whether a world is consequential, active or organic
depends only on its transcendental and the point, not on the body, the
site or the event (`consequential_iff_of_strict`, `active_iff_of_strict`,
`organic_iff_of_strict`; this extends Finding 29). A point can be treated
exactly when it is *treatable*: some non-maximal degree affirms it, and the
supremum of all the non-maximal degrees that affirm it is still below `M`.
For two large families of transcendentals we can say exactly when that
happens.

- **Classical worlds.** A complete Boolean algebra has a treatable point if
  and only if it is the four-element algebra `{µ, a, ¬a, M}`
  (`boolean_treatable_iff`). The reason is short. If `φ` is treatable, let
  `s` be the supremum of its non-maximal affirmations. Then `s` itself
  affirms `φ` and is below `M`, so it is the largest non-maximal degree
  affirming `φ`. Nothing lies strictly between `s` and `M`, since such a
  degree would affirm `φ` without being below `s`; so `¬s` is an atom. Nor
  can `s` be split into two disjoint nonzero pieces: a point respects
  joins, so it affirms one of the pieces, and that piece joined with `¬s`
  is an affirmed degree that is neither below `s` nor `M`. So `s` is an
  atom too, and a Boolean algebra whose top is the join of two atoms has
  exactly four elements. So in every other classical world, finite or infinite, atomic
  or not, with however many points, no strict body ever treats any point.
  Classical worlds are Badiou's own standard examples (Section 4).
- **Linear worlds.** If the transcendental is a chain, a point is treatable
  if and only if some non-maximal degree affirms it and `M` is not the
  supremum of the degrees below it (`linear_treatable_iff`). A truth
  requires the maximum to be *isolated from below*. In `ℕ ∪ {∞}` no point
  is ever treated (`ENat_no_truth`), and the same argument applies to any
  chain whose maximum is a limit, such as the real interval `[0, 1]`.

There are therefore whole classes of worlds, with points, events and bodies
as large as one likes, in which no truth can be created. What survives is
the weaker statement that truths are possible *in some worlds*
(`all_hold`), and Finding 51 below says exactly which.

**All worlds: which transcendentals admit a truth (Finding 51).** Finding
34 settles two families. The general question, in which worlds a truth is
possible at all, has an exact answer for every frame, and complete answers
for finite worlds and for the worlds of open regions of familiar spaces
(`BookI/TruthWorlds.lean`). Book VI had put the weight on this capacity:
"it is the capacity to treat the point that matters, what I have called the
existence of an organ for the point" (p. 433), and Badiou names its
failure: "there are worlds in which the point is not treated. These are
inorganic worlds" (p. 491).

*The criterion.* A point `φ`, in Book VI's sense, is treatable if and only
if there is a degree `s` that is a **coatom** (`s ≠ M`, and nothing lies
strictly between `s` and `M`), that `φ` affirms, and under which every
non-maximal degree affirming `φ` lies (`treatable_iff_coatom`). The proof
is the first half of the Boolean argument above, now for every frame: the
supremum `s` of the non-maximal affirmations is affirmed, because points
conserve envelopes, and anything strictly above it is affirmed, because
points are monotone, so it is `M`. Under the strict postulate `s` is the
degree of the organ. So **the organ of any body that treats a point sits
immediately under the maximum**: Badiou's room below `M`, the envelope that
"is not forced to have the maximum value M" (p. 491), must be exactly one
step deep, and every non-maximal degree that affirms the point must already
be gathered under that one degree.

*Two obstructions, in every world.* If there is no coatom, as in `ℕ ∪ {∞}`,
`[0, 1]`, every atomless Boolean algebra and every world dense below its
maximum, no point is treatable (`not_treatable_of_no_coatom`). And if there
are three distinct coatoms, no point is treatable
(`not_treatable_of_three_coatoms`). The argument is five lines. Let `s` be
the coatom of a treatable point and `d`, `e` two other distinct coatoms.
Then `d ∪ e = M` (`coatom_sup_eq_top`), so by distributivity
`s = (s ∩ d) ∪ (s ∩ e)`; the point affirms `s` and conserves unions, so it
affirms `d` or `e`; and an affirmed coatom lies under `s`, so it is `s`
(`coatom_eq_of_affirmed`). Of any two coatoms other than `s` one would have
to be `s`, which is absurd. Both obstructions need only the plain postulate
of materialism, not the strict one: in such worlds nobody lives
(`nobody_lives_of_three_coatoms`, `nobody_lives_of_no_coatom`).

*Two sources of truth.* If the non-maximal degrees have a supremum below
`M` (the maximum is isolated), every point affirming some non-maximal
degree is treatable (`treatable_of_isolated`), the general form of the
chain case. And if two coatoms `s`, `t` cover everything below `M`, every
point that affirms `s` and denies `t` is treatable
(`treatable_of_two_coatoms`).

*Finite worlds.* Suppose every degree below `M` lies under some coatom, and
the world has enough points in Book VI's sense (Section 13.3). Then a point
is treatable if and only if the world has a degree strictly between `µ` and
`M` and at most two coatoms (`truth_iff_of_enoughPoints`). Every finite
world meets both assumptions; the new ingredient is that every world
without infinite descending chains has enough points, through points of the
form "at least `j`" for a minimal `j` (`exists_point_of_not_le`,
`enoughPoints_of_wellFoundedLT`). So **in a finite world under the strict
postulate, someone lives if and only if the transcendental has an
intermediate degree and at most two coatoms** (`finite_truth_iff`,
`finite_life_possible_iff`). Both assumptions are needed for infinite
worlds, as the complete answer below proves (`atonic_two_two`,
`atonic_newTop`).

*Topological worlds.* The standard frame is the set of open regions of a
space, and each place `y` gives a point, "the region contains `y`"
(`placePoint`). If the space is `T₁` (single places are closed, as in every
metric space), the complement of a place is a coatom (`isCoatom_coPlace`),
and different places give different coatoms (`coPlace_injective`). Hence
**the world of open regions of a `T₁` space admits a truth if and only if
the space has exactly two places** (`t1_truth_iff`, `t1_no_truth`), and then
it is the four-element algebra of Finding 34. The line, the plane, Cantor
space and every metric space with three points admit none, although every
place in them is a point of the world.

*A world beyond Finding 34.* The grid `Fin 3 × Fin 3`, two independent
three-step scales ordered coordinatewise, is neither Boolean nor a chain,
and its maximum is not isolated: it is the union of the coatoms `(1, 2)`
and `(2, 1)`. But these two cover everything below `(2, 2)`, so the point
"the second scale is at its maximum" is treatable, with an organ of degree
`(1, 2)` (`Grid.treatable`). The cube `P({0, 1, 2})`, three two-step
scales, has three coatoms and no truth (`Powerset3.not_treatable`). The
general statement about independent scales is Finding 73 below.

**The complete answer (Findings 71–74).** (`BookI/TruthClassification.lean`.)
Finding 51 needed two side conditions to be exact. With no hypothesis on the
frame the answer is the following, and it turns the two sentences once marked
"argued, not formalized" into theorems.

*Finding 71: the points of Book VI are exactly the prime degrees.* A point
`φ` is determined by the envelope `ΣE₀` of the degrees it sends to `0`
(p. 445; `Point.zeroEnv`, `Point.φ_iff`: `φ p = 1` iff `p ≰ ΣE₀`). The new
fact is that `ΣE₀` is a **prime degree**: a degree `z ≠ M` such that
`p ∩ q ≤ z` only if `p ≤ z` or `q ≤ z` (`infPrime_zeroEnv`; if `p ∩ q ≤ ΣE₀`
but neither is, the point affirms both, hence their intersection, which is
below `ΣE₀`). Conversely every prime degree `z` gives a point, "a degree is
affirmed iff it is not below `z`" (`pointOfPrime`), and the two constructions
are inverse (`pointEquivPrime : Point T ≃ {z // InfPrime z}`). Every coatom is
prime (`infPrime_of_isCoatom`: if `p`, `q` are not below the coatom `s`, then
`s ∪ p = M = s ∪ q`, so `M = s ∪ (p ∩ q)`, and `p ∩ q ≤ s` would give `s = M`).
This is the usual identification, in locale theory, of points with prime
elements, proved directly for Badiou's definition; he does not state it.
Atonic worlds are the frames without primes. A truth is then a pair of a
coatom and a prime degree.

*Finding 72: the classification.* **A world admits a truth if and only if there
are a coatom `s` and a prime degree `z` with `s ≰ z` such that every degree
other than `M` lies under `z` or under `s`** (`admitsTruth_iff_pair`). If a
point is treatable, take the coatom `s` of Finding 51 and `z = ΣE₀`: `s ≰ z`
because the point affirms `s`, and a degree other than `M` is affirmed, hence
under `s`, or not, hence under `z`. Conversely the point attached to `z`
affirms `s`, and any affirmed degree other than `M` is under `s`. This
splits into two cases (`admitsTruth_iff`):

- **(A) An isolated maximum over a point** (`IsolatedTopOverPoint`). The
  degrees other than `M` have a greatest element `s` (the maximum is
  *isolated*; `s` is then a coatom), and some prime degree lies strictly
  below `s`: the world of degrees under `s` has a point of its own. Put
  differently, the world is a world with a point and a new maximum on top.
- **(B) Two coatoms that cover** (`CoveredByTwoCoatoms`). There are two
  distinct coatoms such that every degree other than `M` lies under one of
  them.

If `z` is itself a coatom, `z ≠ s` and `(s, z)` is (B). Otherwise some `q` lies
strictly between `z` and `M`, `q ≰ z` so `q ≤ s`, so `z < s`, and every degree
other than `M` is under `s`: that is (A). The theorems of Findings 34 and 51
(`finite_truth_iff`, `t1_truth_iff`, the Boolean and chain theorems) are special
cases. Under the strict postulate, someone lives after an event iff the
transcendental satisfies (A) or (B) (`life_possible_iff_classification`).

*Finding 73: three degrees that exhaust the world; two scales yes, three never.*
If three degrees other than `M` join pairwise to `M`, the world admits no truth
(`not_admitsTruth_of_three`): in (A) any two lie under `s`, in (B) two of the
three lie under the same coatom. Three distinct coatoms are the special case
(Finding 51). For worlds measured on independent scales, a product of
transcendentals with the coordinatewise order, say a world has an *isolated
maximum* if the degrees other than `M` have a greatest element
(`HasIsolatedTop`). A product of two non-trivial worlds never does
(`not_hasIsolatedTop_prod`), so (A) fails, and **a product of two non-trivial
worlds admits a truth iff both factors have an isolated maximum**
(`admitsTruth_prod_iff`): if `c`, `d` are the greatest degrees below `M` in the
factors, `(c, M)` and `(M, d)` are coatoms covering everything below `(M, M)`;
conversely in (B) the two coatoms must lie in different factors, which forces
exactly that (`isolated_of_cover`). And **if three coordinates of a product are
non-trivial the product admits no truth**, whatever the other factors are
(`not_admitsTruth_pi`): the three degrees "everything at its maximum except
coordinate `i`, at `µ`" join pairwise to `M`. Checks: the grid `Fin 3 × Fin 3`
(`admitsTruth_grid`), the four-element algebra (`admitsTruth_bool_prod`), the
cube (`not_admitsTruth_cube`). So the earlier claim about finitely many finite
scales is proved for two scales and for three or more non-trivial scales, with
one scale of at least three steps being `linear_treatable_iff`. Not formalized:
the bookkeeping that reduces "exactly two non-trivial scales among many trivial
ones" to the binary product, and a single theorem about `Π i, Fin (n i)`.

*Finding 74: a new maximum on top, and why both side conditions are needed.*
Add a new element above the maximum of a world `L` (`NewTop L`; Mathlib has the
complete lattice `WithTop L` but not the frame, `withTop_inf_sSup_le` proves
distributivity). **The enlarged world admits a truth iff `L` has a point**
(`admitsTruth_newTop_iff`): its maximum is isolated, its only coatom is the old
maximum, so (B) is impossible, and a prime below the old maximum is exactly a
prime of `L` (`NewTop.infPrime_of_iff`). So a single new summit can rescue a
world that admitted no truth: the open regions of the real line admit none, and
with a new top a truth is possible, because the line has points. The answer is
about the top of the world and little about its richness. And the atonic world
of `BookVI/Atonic.lean`, which has no points, with a new maximum admits no truth
(`not_admitsTruth_newTop_atonic`) although it has an intermediate degree and one
coatom. The old exact answer (`truth_iff_of_enoughPoints`) says that, for a
coatomic world with enough points, a truth is possible iff there is an
intermediate degree and at most two coatoms; the two conditions on the right are
always necessary (`exists_intermediate_of_treatable`,
`atMostTwoCoatoms_of_treatable`), and one example for each side condition shows
they are not sufficient without them. `2 × 2 × B`, with `B` the atonic complete
Boolean algebra (no coatom, since it is Boolean and has no isolate), has exactly
two coatoms `(1, 0, M)` and `(0, 1, M)` (`isCoatom_two_two`) and an intermediate
degree, but `(1, 1, µ)` lies under neither, so it is not coatomic
(`not_isCoatomic_two_two`) and admits no truth (`not_admitsTruth_two_two`, by
three scales; packaged as `atonic_two_two`). The atonic world with a new
maximum is coatomic (`NewTop.isCoatomic`), but its only prime degree is the old
maximum (`newTop_atonic_prime`), so the points do not separate the degrees
(`not_enoughPoints_newTop_atonic`; packaged as `atonic_newTop`).

Read together, these results say that **the summit of a world is at most a
Two, and the Two has two forms**. A truth needs the region just below `M` to be
one last degree with a point under it (A), or two degrees that between them
cover everything below `M` (B). Excluded are no last degree (dense worlds, the
real interval, atomless Boolean algebras), three or more rival last degrees,
a last degree with nothing but emptiness beneath it (the atonic world with a new
top), and two last degrees that do not exhaust the world (the third scale of
`2 × 2 × B`). Our gloss: (A) is a world one-dimensional near the top, (B) a
world with exactly two independent dimensions near the top, each with a last
step; independence beyond two dimensions and continuity near the top both
destroy truths. The gloss is ours. What a prime degree is philosophically: a
point is a "yes or no" on the degrees of appearing, and the prime-degree form
says what the decision *is*, a threshold `z` such that a degree is affirmed iff
it is not below `z`, and the threshold must be unsplittable. A truth needs a
second ingredient, a coatom `s`, the highest degree short of full existence,
that the decision affirms and that bounds everything it affirms short of full
existence. The two are independent: pointless worlds have coatoms but no
threshold, and worlds with many thresholds can have too many coatoms. Not
formalized: the topological reading (in `Opens X`, coatoms are complements of
minimal non-empty closed sets and primes are complements of irreducible closed
sets). Badiou introduces the point
"in the form of an alternative" (p. 399); on this result a world can host a
truth only if its maximum is itself at most two-sided. The parallel is our
gloss, not his. The results concern Book VI points, which conserve
envelopes; for Book VII's weaker point-like maps the three-coatom
obstruction fails, but Badiou's points are the Book VI ones. And the
positive results, like Finding 34, are about treatability, which equals
treatment under the strict postulate.

### 14.6 What is it to live?

**What Badiou says.** The book's Conclusion turns the five conditions into
an answer to the question "what is it to live?" (p. 507). One must not only
identify a trace but "enter into its composition, to become an active
element of this body" (p. 508), and "it is thus required that the world
not be atonic" (p. 508). "To live is thus an incorporation into the present
under the faithful form of a subject" (p. 508). The Conclusion ends with a
promise: "Every human animal can tell itself that it is ruled out that it
will encounter always and everywhere atonicity, the inefficiency of the
body or the dearth of organs capable of treating its points" (pp. 513–514),
and "To live is possible" (p. 514).

**What we formalized.** This passage is not technical, and Badiou gives no
formal definition of living. We formalize the sentence of p. 508 as
directly as we can: `Lives W ε y` says that `y` is an active element of the
body, that is, an element of the efficacious part, for some point the body
treats. The results are about this paraphrase.

- The living are incorporated, are different from the trace, and exist
  (`Lives.mem_body`, `Lives.ne_trace`, `Lives.exists`). The trace never
  lives, which fits Badiou's remark that `ε` has only "an indifferent
  efficacy" (p. 488), and the dead never do.
- **Under the strict postulate, whether an incorporated element lives
  depends only on its degree of existence**: `y` lives if and only if `Ey`
  affirms some treatable point (`lives_iff_of_strict`).
- Life is possible in a world if and only if its transcendental has a
  treatable point (`life_possible_iff`). Nobody lives in any classical
  world other than the four-element one (`classical_nobody_lives`). In the
  chain `0 < 1 < 2`, the element of degree 1 lives (`chain_one_lives`).
- Someone lives in a strict post-evental world iff the transcendental has an
  isolated maximum over a point, or two coatoms that cover everything below
  the maximum (`life_possible_iff_classification`, Findings 71–72).

**What it means.** The promise of pp. 513–514 is a claim about which
transcendentals the worlds we pass through have. Nothing in the theory
supports it. On the contrary, the "dearth of organs" is the normal case for
classical worlds and for any world whose maximum is approached by smaller
degrees. For the promise to hold, some of the worlds a human animal
inhabits would have to be worlds whose maximum has at most two immediate
predecessors, gathering the relevant degrees beneath them (Finding 51);
classical worlds qualify only in the four-element case, and the worlds of
regions of the line or the plane never. Badiou gives no argument that the
worlds we inhabit are of this kind. For finite worlds under the strict
postulate, "can anyone live here?" is decided by counting coatoms. Two further
consequences sit badly with the Conclusion. First, under the postulate,
whether a given person "lives" depends only on how intensely they appear,
not on anything they do in the body, while the Conclusion presents
incorporation as a decision. Second, this is again the postulate of
materialism at work (Finding 29): by filling every body with elements of
every degree, it removes the body from the conditions for a truth.
Section 18 returns to this.

---

## 15. The formal theory of the subject (Book I)

### 15.1 What Badiou says

Book I comes first but, as Badiou explains, depends on everything after it:
"The intellectual strategy that governs Book I is the following: to show from
the outset that which is only fully intelligible at the end" (p. 45). It can
come first because "the theory of the subject is essentially formal" (p. 46):

> "The fact that the theory of the subject is formal means that 'subject'
> designates a system of forms and operations. The material support of this
> system is a body, and the production of this ensemble—the formalism borne
> by a body—is either a truth (faithful subject), a denial of truth (reactive
> subject) or an occultation of truth (obscure subject)." (p. 47)

The theory needs only an event's trace `ε` and a body `C`: "It is enough for
us to suppose that a real rupture has taken place in the world, a rupture
which we will call an event, together with a trace of this rupture, ε, and
finally a body C, correlated to ε" (p. 50). A third letter, the *present* `π`,
is what the subject produces:

> "We will call present, and write π, the set of consequences of the evental
> trace, as realized by the successive treatment of points." (p. 52)

The running example is Spartacus's slave revolt of 73 BC, whose trace is the
statement "We slaves, we want to return home" (p. 51). A *point* is a yes/no
the situation imposes on the body: "Is it really necessary to march south,
or to attack Rome?" (p. 51). The body is never wholly in the present; it is
divided by the points it treats, and this division is marked by *erasure*,
"under its subjectivated form, the body is therefore inscribed as '¢'"
(p. 53).

There are five operations, "subordination, erasure, implication, negation
and extinction" (p. 453), written as a bar (as in a fraction: what is above
dominates what is below), a slash, `⇒`, `¬` and a strike-through. With them
Badiou writes three *mathemes*, one per figure of the subject.

- **Faithful subject** (p. 53): the trace `ε` over the divided body `¢`,
  producing the present: `(ε / ¢) ⇒ π`. "A divided (and new) body becomes,
  under the bar, something like the active unconscious of a trace of the
  event" (p. 53). The subject "is not contained in any of the letters of its
  matheme, but … it is the formula as a whole" (p. 53).
- **Reactive subject** (p. 56): the negated trace `¬ε` over the *whole*
  faithful formula, producing an extinguished present `π̶`. Reaction is not
  the old resisting the new: "every reactive disposition is the contemporary
  of the present to which it reacts" (p. 54). "When the law of the negation
  of any trace of the event imposes itself, the form of the faithful subject
  passes under the bar, and the production of the present exposes its
  deletion" (p. 56).
- **Obscure subject** (p. 60): `C ⇒ (¬ε ⇒ ¬¢)` over `π`. It invokes "a full
  and pure transcendent Body, an ahistorical or anti-evental body (City,
  God, Race…)" (pp. 59–60), and "it is the present itself that falls under
  the bar" (p. 59).

The three *destinations* follow: "The faithful subject organizes its
production, the reactive subject its denial (in the guise of its deletion)
and the obscure subject its occultation (the passage under the bar)"
(p. 62). They come in an order, since "it is not because there is reaction
that there is revolution, it is because there is revolution that there is
reaction" (p. 62). Book I closes by crossing the three figures with the four
truth procedures (politics, art, love, science) and writing the trace of
each as a formula (pp. 72–78).

Later books tie the letters to the Greater Logic. The trace is the former
inexistent of the site, so that "in the post-evental world, we therefore
have Eε = M" (p. 596). The body is the set of `x` with `Id(x, ε) = Ex`
(p. 484). The present is "a predicate attributable to consequences:
(π = ε →( ))" (p. 453), or, in the dictionary, "the set of consequences in a
world of an evental trace", unfolding "to the extent that a body is capable
of holding some points" (p. 592). So Book I can be checked twice: as the
formal language it is on the page, and through these later definitions.

### 15.2 What the formalization confirms

**The mathemes as a language** (`BookI/Matheme.lean`). The mathemes are terms
of an inductive type with three letters and five operations, and the three
figures and Furet's two formulas (p. 57) are defined exactly as printed. One
syntactic definition, the *principal bar* (the first bar from the top, with
what is above it the "dominant instance" and what is below it the
"unconscious"), reproduces every one of Badiou's readings:

- the faithful subject's unconscious is the divided body `¢`; the reactive
  subject's dominant instance is `¬ε` and its unconscious is the whole
  faithful formula ("the form of the faithful subject nonetheless remains
  the unconscious of the reactive subject", p. 56); the obscure subject's
  unconscious is `π` (`faithful_unconscious`, `reactive_unconscious`,
  `obscure_unconscious`);
- `¢` is under two bars in the reactive matheme, "held under a double bar"
  (p. 56) (`body_double_bar`);
- the destinations can be read off where the present sits: production, denial
  and occultation for faithful, reactive and obscure (`destinations`);
- the order production → denial → occultation holds as containment:
  reaction contains the whole faithful formula (`faithful_mem_reactive`);
  occultation contains reaction's `¬ε` but neither the faithful nor the
  reactive formula (`negTrace_mem`, `obscure_dearticulates`), which is
  exactly Badiou's contrast between reaction, which "conserves the form of
  the faithful subject as its articulated unconscious", and the obscure
  subject, which "de-articulates" it (p. 61).

**Incorporation is the production of consequences** (`BookI/Semantics.lean`).
With the trace read as in Book V and consequence as Book V's `Ea ⇒ Eb`, an
element belongs to the body exactly when its identity to the trace equals
its degree of consequence (`mem_body_iff_conseq`). This is a precise version
of Badiou's "a subordination of the body to the trace, but solely in view of
an incorporation into the present, which can also be understood as a
production of consequences" (p. 52).

### 15.3 What fails, and why

**Finding 26: the operations are miscounted.** "There are four operations:
the bar, the consequence (or implication), erasure (the diagonal bar) and
negation. The appearance of a fifth, negation, is a matter of effects more
than of acts" (p. 49). Negation is named twice. Every other list (pp. 62,
453, 570) has five distinct operations, the fifth being extinction, and the
formalization needs all five.

**Finding 27: the present as a predicate is just existence.** Read
literally, p. 453 makes the present the predicate `π(x) = (Eε ⇒ Ex)`. Since
`Eε = M` after the event, `π(x) = Ex` for every `x` (`presentDeg_eq_E`).
Every element that exists after the event is then "a consequence of the
trace" to exactly the degree it exists, whether or not it belongs to the
body. In the event `NoDeath` the site is maximally a consequence yet outside
the body (`NoDeath.site_present_not_body`). So the formula on p. 453 cannot
be the present Badiou means; the point-based definition (pp. 52, 592) is
needed.

**Finding 28: after the event, negating the trace says nothing.** Interpret
the mathemes in the transcendental with the Greater Logic's own `⇒` (Book
II's dependence) and `¬` (the reverse), leaving bar, erasure and extinction
as *arbitrary* functions. If `ε` is worth `M`, then `¬ε` is worth `µ`, and
every formula `¬ε ⇒ X` is worth `M`, whatever `X` is (`eval_negTrace_imp`).
So the obscure subject's dominant statement `C ⇒ (¬ε ⇒ ¬¢)` is true *ex
falso* (`obscure_dominant_top`), the obscure matheme does not depend on the
full Body `C` at all (`obscure_indep_body`), and both of Furet's formulas are
maximally true (`furet_top`). Before the event the same formulas have
content: there `¬ε ⇒ X` is worth exactly `X` (`eval_negTrace_imp_before`).
The reactive and obscure figures therefore make sense only if the negation of
the trace is read from the *old* state of the world, as a refusal of the
passage that Book V describes (compare Finding 12). That fits Badiou's prose
well: the reactive subject "pretends that the present π can be obtained
without ε" (p. 57), and the obscure subject's full Body is "fictive" (p. 61).
In the semantics it is fictive in a precise sense: changing it changes
nothing. It also shows that Book I's connectives are not simply the Greater
Logic's, which Badiou concedes when he calls the mathemes "sui generis"
(p. 389).

**Finding 29: what a body can do is fixed by the world, not by the body.**
This is the main result of the Book I formalization (`BookI/Present.lean`).
Take the present to be the set of points the body treats, with "treats" as
in Book VII. Call a point *treatable* if some non-maximal degree affirms it
and the envelope of all non-maximal degrees affirming it is not `M`, a
condition on the transcendental and the point alone.

- Under the postulate, the body contains an element of every degree
  (`exists_body_elem`): the element prescribing the localization `ε ⌠ p`,
  which the postulate makes real, is incorporated and exists exactly to
  degree `p`.
- Hence a treated point is always treatable (`treatable_of_treats`), and if
  the body has no "clones" of `ε` (other elements existing maximally), every
  treatable point is treated (`treats_of_treatable`). Under the strict
  postulate there are no clones (`no_clone_of_strict`), so there the body
  treats a point exactly when the point is treatable
  (`treats_iff_of_strict`).
- **The present does not depend on the body.** Any two events over the same
  transcendental whose post-evental worlds obey the strict postulate have the
  same present (`present_eq`, `present_indep`). The hypotheses are always
  satisfiable (`canonical_strict`).
- Examples: in a two-valued classical world no body treats any point
  (`classical_not_treats`), so such worlds are always "inactive". In the
  Boolean world `P({0, 1, 2})`, the genuine Book VI point "contains 0"
  (p. 441) is never treated (`Powerset3.not_treats`): its two non-maximal
  affirmations `{0, 1}` and `{0, 2}` together cover everything, so the
  efficacious part always synthesizes into the trace. In the chain
  `0 < 1 < 2`, the point "at least 1" is treated by every strict post-evental
  body (`Chain3.treats`).

This contradicts Book I's account of a growing body: "the greater the number
of escaped slaves, the more the Spartacus-subject amplifies and changes in
kind, and the more its capacity to treat multiple points increases" (p. 52).
Under the postulate, which Book VII assumes, the body already contains an
element of every degree, and the set of points it can treat is fixed by the
transcendental. For the same reason, two of Book VII's five conditions for a
truth (pp. 490–491), that enough elements of the site be incorporated and
that elements other than `ε` decide the point, are automatic whenever the
transcendental has a non-maximal degree affirming the point. Section 14.5
develops this into a complete analysis of the five conditions.

**Finding 30: the traces of the truth procedures are empty inside one
world** (`BookI/Traces.lean`). The traces in Badiou's typology are written
with Greater-Logic signs, so one can ask what they say.

- *Art and science*, `¬f ⇒ f`: inside one world this holds exactly when
  `¬f = µ` (`art_trace_iff`). In a Boolean world that means `f = M`; in a
  chain it holds of everything that exists at all, so it marks nothing
  (`art_trace_boolean`, `art_trace_linear`). Read across an event, with `¬f`
  evaluated before and `f` after, the trace of a formerly inexistent `f` says
  exactly that `f` now exists maximally (`art_trace_inex`), and for the
  site's proper inexistent it is equivalent to the event itself
  (`art_trace_isEvent`). The "spectacular isomorphism between their evental
  traces" (p. 75) that Badiou notes between art and science is that both are
  Book V's generic trace.
- *Love*: if `m` and `f` are absolutely different, `Id(m, f) = µ`, then
  anything below both inexists (`love_lower_inexists`), and if both exist,
  nothing is above both (`love_upper_incompatible`). Across an event, an
  existing element below both makes `m` and `f` identical to at least its
  degree (`love_event`): **the encounter abolishes the "no relation" it
  starts from**. Badiou's "there is no relation between the sexes" (p. 73)
  describes the world before the encounter only.

**Finding 31: two versions of the amorous trace.** The text gives
`(∃u)[u ≤ f and u ≤ m]` (p. 74); Table 1.1 gives `(∃u)[m ≤ u and f ≤ u]`
(p. 77). These are the lower and upper readings above, and they are not
equivalent.

### 15.4 Where Book I resists formalization

- **Bar, erasure and extinction** have no counterpart in the Greater Logic.
  The syntax captures everything Badiou says about their *positions*, and the
  semantic results above hold for every choice of their meaning. What they
  mean is not fixed by the text.
- **Resurrection**, the reactivation of a truth in a new world (Spartacus,
  Toussaint-Louverture, the Spartakists), needs a notion of truth as a
  generic subset and maps between worlds with different transcendentals.
  Both are supplied by our own reading, not by the text: truths as points of
  the world of conditions and worlds related by frame homomorphisms
  (Section 15.5, Findings 56 and 59–60).
- **The political trace** `ε ⇒ (St(A) = α)` (p. 72) fixes "the errant
  superpower of the state", which in *Being and Event* is the undetermined
  excess of `|P(A)|` over `|A|`. With `⇒` read as forcing (Finding 56) it can
  be stated and checked (Findings 57–58).
- **The tables of affects and names** (pp. 77–78) are a classification, not a
  theory; there is nothing to prove.

### 15.5 Resurrection and the political trace, read with forcing (Findings 56–60)

*Lean:* `BookI/PoliticalTrace.lean` and `BookI/Resurrection.lean`, the first
files of the *Logics of Worlds* library to import the *Being and Event*
library (Part IV).

**What Badiou says: the political trace.** Book I sorts subjects by their
truth. For politics, "the world exposes a variant of the gap between the
state and the affirmative capacity of the mass of people, between A
(presentation) and St (A) (representation)" (p. 72). The distance between the
state and the mass possesses "the characteristic of being errant or without
measure" (p. 69); the power of the state "is devoid of any fixed measure. It
is like a superpower without a concept" (p. 70). If the event is political,
what endures from its site "is a trace, a fixed measure of the power of the
state, a halting-point (for thought) to the errant character of this power"
(p. 70), and the typology states it in one line: "The superpower of St (A) is
errant. The event fixes it: ε ⇒ {St (A) = α}" (p. 72). The mathematics behind
"errant" is named elsewhere, never as forcing: "theorems of Gödel and Cohen"
(p. 357), and, in the Notes, that for an infinite set the set of parts may
have "a more or less arbitrary cardinality, in any case one that is as large
as one wants" (p. 549). The dictionary adds that the consequences of the
trace form "a generic set in the sense given to this word by the
mathematician Paul Cohen" (p. 586).

**What Badiou says: resurrection.** Production, denial and occultation have a
fourth destination: "a resurrection presupposes a new world, which generates
the context for a new event, a new trace, a new body—in short, a
truth-procedure under whose rule the occulted fragment places itself after
having been extracted from its occultation" (p. 65). Archimedes's writings
"became unreadable, in a very precise sense: they were in discord with all
the subjective formalisms" (p. 66) until Galileo, Pascal and Fermat. From
this comes a principle and a definition:

> "every truth is eternal; of no truth can it be said, under the pretext that
> its historical world has disintegrated, that it is lost forever. That which
> suspends the consequences of a truth cannot simply amount to a change in the
> rules of appearing. An act is needed, of denial or occultation" (p. 66)

> "every faithful subject can also reincorporate into the evental present the
> fragment of truth whose bygone present had sunk under the bar of
> occultation. It is this reincorporation that we call resurrection" (p. 66)

The whole is "an empirical historicization of the eternity of truths"
(p. 67). The book has no map between worlds; Books II to VII treat one world
at a time.

**Three choices that are ours, not Badiou's** (see Section 17.1). Neither
passage can be checked without a model, and every verdict below depends on
three decisions. (1) `⇒` is read as the forcing relation: the formula
`ε ⇒ φ` uses the dependence of Book II (p. 171), and we take the conditions
of a forcing poset, ordered by "says more" (Badiou's domination, p. 365), and
the lower sets of that preorder as the transcendental, so that `ε ⇒ φ` is
Kripke–Joyal implication, which is Kunen's weak forcing as the vendored
library defines it. (The correspondence between forcing and Heyting-valued
and sheaf semantics is classical, Scott–Solovay and Fourman–Scott; only the
fit with the library's concrete relation is new.) (2) The trace is a condition,
existing at exactly the conditions that extend it, which fits Book V's
`Eε = µ` before the event and `M` after, at the generic point. (3) A change
of world is a frame homomorphism `g : T₂ → T₁`, reading each new degree as an
old one, which carries every old point `x` to the new point `x ∘ g`. This is
the weakest notion giving "the same truth in another world" any content, and
it is functorial.

**Finding 56: the Greater Logic's `⇒` is forcing, and statements and truths
live in different worlds.** The *world of conditions* is the lower sets of a
forcing poset, a complete Heyting algebra, so a transcendental in Book II's
sense. A statement gets as its degree the set of conditions that force it.
Implication is dependence (`value_imp`), negation is the reverse
(`value_not`), "for all" is the meet over names (`value_all`). An equation
between names has a symmetric transitive value and every name exists to the
maximal degree (`nameEq_self`), so the names form an object of the world
(`namesAppearing`) with no proper inexistent; that is why the plain "for all"
of p. 181, which fails in general (Finding 40), is harmless here. A point
of this world is a filter of conditions (`filterPoint`), and a *generic*
filter is a point that decides every sentence as the extension does
(`filterPoint_value`, the truth lemma of Meditation 36). Then `⇒` is forcing
on the nose: `(↓ε ⇨ value φ) = M` iff `ε ⊩ φ` (`trace_imp_eq_top_iff`), and
after the event, if `ε` is in the generic part, `φ` holds in the extension
(`veridical_of_trace`); with Book V's trace, `ε ⇒ X` is vacuously `M` before
and worth `X` after (`trace_imp_before`, `trace_imp_after`). A statement is
*errant* exactly when some condition forces it and some forces its negation
(`errant_iff`), Badiou's aleatory third case (p. 414, in the corrected form
of Finding 42). New structure: every value of a statement is a *regular*
degree (`value_isRegular`), because forcing is dense. So statements live in
the classical world of regular degrees, the Cohen algebra of
`BookVI/Atonic.lean`, which under Badiou's principle of choice (every
condition has two incompatible extensions, p. 365) is atonic and has no point
at all (`split_of_choice`, `regular_world_atonic`), while the world of
conditions has the generic point (`generic_point_not_a_statement_point`). **A
truth is a point of the world of information, never of the world of
statements.** One trace is never generic either: the filter generated by one
condition misses the dense set of conditions that are stronger or
incompatible (`principal_filter_not_generic`), and a generic part is never an
element of the situation it is generic for (`generic_not_named`, the
counterpart of Finding 41's `IsGeneric.notMem` for models of ZFC). This
reading is ours; it fits Badiou's own dictionary entry (p. 586) and his
saying that a truth is "constructed as the generic part of a world" (p. 63).

**Finding 57: the event does not fix the measure; the choice of conditions
does.** Badiou writes that the event fixes the power of the state
(`ε ⇒ {St (A) = α}`, p. 72). In Cohen's own world the value of "the continuum
hypothesis fails" is `M` and that of CH is `µ` (`cohen_value_not_CH`,
`cohen_value_CH`; for conditions over any cardinal above `ω₁`,
`cohenAt_value_not_CH`). So `ε ⇒ ¬CH` holds for *every* condition, even the
empty one (`cohen_trace_fixes_measure`), and every generic point affirms it
(`cohen_point_fixes_measure`): the trace selects nothing. What differs is the
forcing notion, and over one situation there are several: a countable
situation satisfying CH, the constructible universe of a countable model, over
which Cohen's conditions force `¬CH` from the empty condition
(`forcing_notions_differ`). Errancy lives *between* choices of conditions, and
inside one world a statement is errant only if conditions on both sides can
be reached. By the standard homogeneity of Cohen's poset (not formalized), no
sentence about the ground situation with ground parameters is errant in a
Cohen world; the errancy there belongs to statements about the generic. To
make a trace decide a measure one needs a different poset, a sum of
incompatible branches each forcing its own value, a legitimate site for a
political event but not Cohen's. So Badiou's sentence is true of a suitably
designed site and imprecise as a reading of Meditation 36: the design of the
site fixes the measure, and the trace only says in which branch we are.

**Finding 58: errant, but not lawless.** "Without measure" (pp. 69, 70, 549)
means unbounded and undecided, not arbitrary. The state of a presentation
always exceeds it (`state_exceeds`, Cantor), for a finite presentation the
measure is `2ⁿ` in every situation, so there is nothing to fix
(`finite_measure`), and for an infinite one it has cofinality above `#A`
(`measure_cofinality`, König), so for a countable presentation it is never
`ℵ_ω` or any cardinal of countable cofinality (`measure_ne_aleph_omega`).
Errancy needs an infinite `A`, and p. 549's "more or less arbitrary" is right
only with its "more or less". It is the same fact as Findings 37 and 53, seen
from the Greater Logic.

**Finding 59: resurrection, eternity is cheap, and the new event is
irrelevant.** Along every translation every point goes to a point and carrying
composes (`carry`, `carry_id`, `carry_comp`). In this sense "every truth is
eternal" and "a circulation of the present" (p. 67) are both true, and cheap.
What is not cheap is treatment. The old point is *resurrected*, that is, its
image is treatable by a body of the new world, exactly when the non-maximal
new degrees it affirms have a largest element, a degree just below the
maximum (`resurrects_iff_coatom`, from Finding 51's `treatable_iff_coatom`).
It is a condition on the new transcendental and the translation only. In
particular a new event, trace and body, which p. 65 stresses, make no
difference: two events over one transcendental reincorporate exactly the same
old fragments, whatever their sites and traces (`reincorporates_iff`,
`reincorporates_indep`). And into a world that admits no truth nothing comes
back (`no_resurrection_of_truthless`, `no_resurrection_of_three_coatoms`,
`no_resurrection_of_no_coatom`).

**Finding 60: p. 66's "cannot simply amount to a change in the rules of
appearing" fails.** Badiou says that what suspends the consequences of a
truth is never merely a change of logic: an act of denial or occultation is
needed. A change of transcendental alone can suffice. The two-place world
`Opens Bool` has a treatable point, the place `true`
(`twoPlace_treatable`). Along the translation induced by the inclusion of the
two places into a three-place discrete world it becomes the place `0`, and no
body of the new world can treat it, because that world has three coatoms
(`no_resurrection_into_three_places`); the same holds in any `T₁` space with
three or more places, the real line included (`t1_no_truth`). The cycle closes:
the same point is treatable in the old world, untreatable in the three-place
world, and treatable again in a later two-place world, as point and as body
(`occultation_and_return`, `occultation_and_return_treats`). So the logic alone
empties the present, and the Archimedes story needs no scholastic act to
explain why his writings were unreadable for centuries, only a world whose
logic admits no truth; the Renaissance is a world that admits it again.
Badiou's insistence on an *act* may be an ethical thesis (someone is
responsible for occultation), which the model cannot test, since acts have no
semantics here (`BookI/Matheme.lean` has their syntax only). What the model
does show is that acts are not needed to explain the suspension. The claim
holds in the weak sense of Finding 59 (eternity) and fails in the strong one
(only an act suspends). (Refined by Finding 70: what a change of logic cannot
suspend is the geometric content of a truth, its invariants; it suspends only
the present and the negative and infinite universal content.)

**What it means.** One logic, not two: the Heyting algebra of *Logics of
Worlds* and the forcing relation of *Being and Event* are one structure seen
from two sides. A degree is a set of conditions closed under weakening,
dependence is forcing implication, "for all" is a meet over names, points are
filters. Book VI's two themes, points and atonic worlds, and *Being and
Event*'s two themes, the generic and the situation, are one distinction: a
truth is a point of the information, never of the statements, which is why
Badiou can say that a truth is constructed as the generic part of a world and
that it is indiscernible from inside. A trace is not a truth: the date of a
rising is one fact, the truth the open-ended sequence it initiates, which no
state predicate can name. And the obscure subject, which invokes "a full and
pure transcendent Body, an ahistorical or anti-evental body (City, God,
Race...)" (pp. 59–60), a totality the situation can name, pulls the opposite
way to a generic part, which no name of the situation reaches; this is an
interpretive remark, not a theorem.

**Not done.** The reading of `⇒` as forcing and the translations between
worlds are ours, and if "change in the rules of appearing" means a change
inside one transcendental the model has nothing to say. The atonic results
are conditional on the principle of choice, a routine check for Cohen's poset
that the library does not carry out. The exact value `|𝒫(ω)| = ℵ₂` in the
Cohen extension and forcing CH (`Add(ω₁, 1)`) are not in the library, so no
single world with an errant CH has been built (a sum of two posets would give
one). Re-testing the present under Veilahti's split of the postulate
(Section 19.1, item 4) is untouched.

### 15.6 The postulate split in two (Findings 61–65)

*Lean:* `BookI/PostulateSplit.lean`. It answers Section 19.1, items 1 and 4.

**What Badiou says.** The postulate of p. 250: "If a given atom, defined by the
function a(x), is identical to a single atom of the type a(x)—in other words,
if there exists a single a ∈ A such that for every x ∈ A we have
α(x) = a(x) = Id(a, x)—we will say that the atom α(x) is real", and the
postulate is "every atom is real". The very next page denies half of it: "It
does not follow from this that two ontologically different elements a and b
prescribe different atoms" (p. 251). The wording of p. 250 reads as existence
and uniqueness, the remark of p. 251 denies uniqueness; this is Finding 4. The
note to Book III admits the wavering: "the formal treatment of this definition
… is not completely rigorous", and Badiou keeps the formulation on the ground
that "the mathematical uncertainty had no consequences for the argument. The
formal distortion—which basically replaces 'in biunivocal correspondence to'
with 'prescribed by', and 'isomorphic' with 'identical'—does not in fact carry
over into the consequences" (p. 534). Destivère's letter says what the repair
would be: "you will be obliged to reinforce the axiom of materialism so as to
place A in bijection with the atomic components of (A, Id)" (pp. 534–535).
So Badiou's text already separates the two halves of "every atom is real": the
map `a ↦ Id(a, ·)` from `A` to its atoms is *onto* (**existence**, what he
keeps) and *one-to-one* (**uniqueness**, what Destivère asks for and he
declines). His claim that nothing depends on the difference is one the library
can test, and Book I is a good place to test it.

**Veilahti's split, and a caveat on our reading of it.** Veilahti's paper
("Alain Badiou's Mistake: Two Postulates of Dialectical Materialism", arXiv
1301.1203) splits the postulate into a *weak* half (the world is a Grothendieck
topos over the sets) and an *atomistic* half (the subobjects of `1` generate
it, so it is localic), Badiou's postulate being the strong form, weak plus
atomism. **We could not download the paper**: what follows rests on
paraphrases from a summarizing reader that saw only the first part of the text,
never its Sections 10–12, and none of it is quoted. Two statements as reported
fail: a weak postulate stated without *boundedness* is too weak (the effective
topos has a geometric morphism to the sets and is not Grothendieck), and "the
morphism is bounded iff atomism holds" is false (`Sets^G` for a nontrivial
group `G` is Grothendieck and fails atomism; atomism for a Grothendieck topos
is localicity). These may be the reader's slips rather than Veilahti's; the
substance, Grothendieck against localic, is standard.

**Finding 65: Veilahti's two halves both hold in Badiou's format; the cut that
bites is existence against uniqueness.** The world of T-sets is the topos of
sheaves on `T` (`World.equivSheaf`, Section 11.3), which is localic by
construction, so both halves hold before any postulate is imposed. Atomism
holds in the most concrete form: arrows agreeing on atoms are equal
(`World.hom_ext_atoms`). The atomistic half is not something the postulate
adds; it is the format, and a test of Book I "with and without atomism" would
need worlds the format cannot express. What it cannot express is, for instance,
`Sets^G`, where the global truth values are two-valued, a free `G`-set has no
atoms, and the world's points form a groupoid that a point `T → 2` cannot carry
(argued, not formalized). Book I's theory of treating points is a theory of
global points, so this is what a non-atomistic Book I would have to change. The
cut available in the library is the postulate's own:

| Half | Statement | Lean | Analogue in Veilahti's terms |
|---|---|---|---|
| Existence | the map `a ↦ Id(a, ·)` is onto | `Materialist` | the weak half: the gluing of the sheaf condition |
| Uniqueness | the map is one-to-one | `Separated` | the atomistic half at the level of elements |
| Both | bijection | `StrictMaterialist` (`strictMaterialist_iff`) | a complete `T`-set; Destivère's reinforcement |

This translation is an analogy, chosen because it is Badiou's own cut (p. 251
against pp. 534–535) and the cut where the world sees a difference: the
category of objects and relations is a Grothendieck topos under the strict
reading, not under the existence reading, and again up to atoms (Section
11.2). It does not claim that uniqueness *is* atomism, which concerns arrows and
holds in every world of the library.

**Finding 61: Book I needs uniqueness at exactly one place, the trace, and
formula 8 is that place.** Let `NoClone` say that every body element of maximal
existence is `ε`: this is formula 8 (p. 487) at the trace, false in general
(Finding 17), implied by uniqueness and equivalent to the injectivity of
`a ↦ Id(a, ·)` at `ε` (`noClone_iff`). A treated point forces it, with no
postulate (`noClone_of_treats`): a clone of the trace affirms every point, so
lies in every efficacious part, so its maximal existence passes to the envelope,
which prescribes the atom of `ε` and is no organ (`not_treats_of_clone`). Under
existence alone, for an object whose trace exists maximally, **the body treats
`φ` iff `φ` is treatable and `NoClone`** (`treats_iff_of_materialist`; the strict
and separated cases are special cases). Likewise the conditions for a truth: the
world is organic iff the point is treatable and the trace has no clone; active
iff some non-maximal degree affirms the point or the trace has a clone;
consequential iff `T` has a degree strictly between `µ` and `M` or the trace has
a clone (`organic_iff_of_materialist`, `active_iff_of_materialist`,
`consequential_iff_of_materialist`). Clones are fake bodies: they satisfy
conditions 3 and 4 trivially and spoil condition 5. **The present of an event is
either the set of treatable points or empty** (`present_dichotomy`), and life is
possible iff some point is treatable and the trace has no clone
(`life_possible_iff_of_materialist`). So Badiou's p. 534 claim that the formal
distortion "does not … carry over into the consequences" is **false for the
treatment of points as written**: one clone makes the present empty. Finding 29
survives in a sharper form: under existence the body contributes at most one
bit, and the bit can only remove points from the present, never add any, so p.
52's "a growing body treats more" is still false.

**Finding 62: read "other than `ε`" up to atoms and uniqueness is not
needed; treating is not invariant under isomorphism of worlds.** If the
efficacious part is `{x ∈ body | x prescribes another atom than ε, φ(Ex)}`, the
body treats `φ` iff `φ` is treatable, from existence alone, in fact from
restriction and gluing of the trace (`efficaciousR`, `TreatsR`, `treatsR_iff`).
This is the repair already used for the organ (Finding 18). The cost of not
making it: `thicken W` gives every element a twin that appears absolutely
identical; it satisfies existence, violates uniqueness (`thicken_not_separated`),
and is *isomorphic to `W` in the world* (`thickenIso`). Over the three-element
chain the canonical object treats the point "at least 1", and its double treats
nothing (`doubled_chain`, `not_treats_thicken`). Two objects that are the same
object of the world differ in what they treat.

**Finding 63: without existence the body matters, in both directions.** The
object `truncated`, with the trace and one element of degree `{0, 1}` in the
Boolean world `𝒫({0, 1, 2})`, treats the point "contains 0"
(`treated_not_treatable`), which no materialist body can treat
(`Powerset3.not_treats`). The object `solo`, with the trace alone in the
three-element chain, does not treat the point "at least 1", which is treatable
(`treatable_not_treated`). Neither is materialist. This is a first answer to
Section 19.1, item 1: weaken existence and what a subject can do depends on its
body. The price is the same as in Finding 62: every `T`-set is isomorphic in the
world to a materialist one (`World.equivIndexed`, Section 11.2), so the
dependence is on how the object is *presented*. To make the body matter in the
world, the definition of the body has to change, not the postulate.

**Finding 64: the negative results need only restriction of the trace.** If the
trace can be localized to every degree (`Localizes`, which follows from
existence), a treated point is treatable (`treatable_of_treats_of_localizes`),
hence `not_lives_of_localizes`, `classical_nobody_lives_of_localizes`, and every
"no truth in this world" result of Findings 34 and 51. Existence is used twice
in Book I: for *restriction* (the localization `ε ⌠ p` of the trace is
prescribed by some element, `Materialist.localizes`) and for *gluing* (every part
of the body has an envelope, by P.7, `Materialist.envelopes`). The negative
results need the first only. So "no truth here" is robust; "a truth here" is
the delicate claim, and rarity (p. 491) survives every weakening tried.

**What it means.** The body matters by one bit, and the bit is an artifact. By
the localization law every element of the body of `ε` prescribes the atom
`ε ⌠ Ex`, so up to atoms the body is the set of degrees some body element
realizes; existence says every degree is realized, uniqueness says each is
realized once. That is why the present is read off the transcendental: the body
is a copy of `T`. The pattern of Section 16 is now located: every place where
the proofs need uniqueness (Findings 1, 9, 11, formula 8, the organ, Book V's
destruction theorem) is a place where `a ↦ Id(a, ·)` is used as if it were
one-to-one. And Veilahti's diagnosis is not refuted by the fact that both of
his halves hold in the library; it is the reason the library cannot see what he
sees, because Badiou's format builds in the localic reduction. Whether Book I's
results survive a non-localic world is a question about a new formalization of
Books III and VI over a general site, not about the postulate as stated.

**Not done.** The repaired reading is proved for treatment only; the
conditions, life and resurrection under it follow by the same proofs but are not
written out. Book V's `huniq` was not re-tested. A genuine event over a chain
whose post-evental world has a clone of the trace, so that the literal present
is empty and the repaired one is not, is easy to build from `thicken` but not
built. The converse of `Materialist.localizes` and `.envelopes` is not proved.

### 15.7 What travels from world to world (Findings 66–70)

*Lean:* `WorldProtocol.lean`, `WorldTranslation.lean`,
`WorldTranslationExamples.lean` and `BookI/TranslationPoints.lean`.

Section 15.5 asked what happens to a *truth* when the world changes and
answered with points: every point can be carried, and whether the new world
can *treat* it depends on the new logic alone. This section asks the matching
question about *statements*. A truth that has arrived in a new world meets new
objects, and the protocol of evaluation of Section 11.7 says what is true of an
object. What does the carried truth say about the objects of the world it has
arrived in?

**What Badiou says.** On eternity: "every truth is eternal; of no truth can it
be said, under the pretext that its historical world has disintegrated, that it
is lost forever. That which suspends the consequences of a truth cannot simply
amount to a change in the rules of appearing. An act is needed, of denial or
occultation" (p. 66), the schema being "a circulation of the present, which is
to say an empirical historicization of the eternity of truths" (p. 67). In
politics, resurrection "brings to light the egalitarian invariants of every
sequence" (p. 76). In the notes, the state revolutionary rests on "subjective
invariants (constituted here by the conjunction of four predicates: equality,
confidence, will and terror)" (p. 521), and what secures the eternity of truths
"is precisely the fact that they result from a singular process, in a world
disjoined from every other" (p. 520). The text defines neither an invariant nor
a map between worlds. On logic: dependence is `p ⇒ q = Σ{t | p ∩ t ≤ q}`
(p. 171), absolutely true when `p ≤ q`, and for the quantifiers "the operator Π
(the global union, or counter-envelope)" gives "for all" (p. 181). The reverse
of a degree is `Σ{q | p ∩ q = µ}` (p. 168), and "the reverse of the reverse of
a degree of appearance is not necessarily identical to that degree" (p. 107).

**Choices that are ours.** A change of world is a frame homomorphism
`g : T₂ → T₁` from the new transcendental to the old (the choice of Section
15.5): points go forward by `x ↦ x ∘ g`, and an object `(A, Id)` of the new world
is read in the old one as `(A, g ∘ Id)` (`Appearing.translate`; this is, as we
understand it, Fourman and Scott's change of base of `Ω`-sets, not proved in
Lean). There are two readings of what a truth says of a statement in the new
world: *evaluate in the new world* and read the result through `g`, or *bring
the data over* and evaluate with the old logic. The theorems compare the two.
And an **invariant** is read as a *geometric* statement, one built from atomic
predicates by "and", "or" and "there exists", with "the conjunction of four
predicates" (p. 521) as the model case. This reading is ours; the converse (that
only geometric statements are carried) is not proved. If worlds are disjoined
in the strong sense of p. 520 there is nothing to translate and this section has
nothing to say.

**Finding 66: Badiou's protocol of evaluation needs no postulate of
materialism.** Section 11.7 proved that the protocol computes the topos value
of a formula for objects that obey the postulate, which was used at the "there
exists" and "for all" steps, where the topos quantifies over all sections and
the protocol only over elements. The translated objects need not obey the
postulate (a two-element object with distinct, fully existing elements, read
through `{µ, M} → T₁`, is the constant object over `T₁`, and for `p` strictly
between `µ` and `M` the pair "`a` over `p`, nothing elsewhere" is an atom no
element prescribes; checked by hand). So the hypothesis was removed. For any
function of appearing every atom is the join of the real atoms localized to its
own degrees, `α(x) = Σ_a (α(a) ∩ Id(a, x))` (`isAtom_apply_eq_iSup`), a truth map
respects localization (`TruthMap.val_res`), and a section that is not an
element's atom is covered by sections that are. The conclusion is that the
protocol computes the topos value for *every* object (`force_eltTuple'`,
`sentence_val'`). The *logic* of a world does not depend on the postulate; what
the postulate buys is that every section is an element, which matters for
relations between objects (Section 11.9) and for points, not for the truth of a
statement about elements. This fits Badiou's remark that the universes of sets
indexed with and without the postulate are isomorphic (p. 548), checked for the
topos in Section 8 and now for the logic. It is Fourman and Scott's `Ω`-set
semantics in the library's packaging: a sharpening of Findings 11 and 40, not a
discovery about `Ω`-sets.

**Finding 67: geometric statements travel, positive ones can only gain.**
Fix `g`, an object of the new world and an interpretation of the predicates;
`evalR` is the protocol with existence written in, with the degrees of the
predicates given directly on elements.

| Statement | The two readings | Lean |
|---|---|---|
| atomic, "and", "or", "there exists" (*geometric*) | equal: `‖φ‖' = g ‖φ‖` | `evalR_translate_of_geom` |
| also "for all", and "implies" or "not" with a geometric hypothesis (*positive*) | `g ‖φ‖ ≤ ‖φ‖'` | `le_evalR_translate_of_pos` |
| "not", "not not", infinite "for all", "implies" with a non-geometric hypothesis | no relation in general | Finding 68 |

(In the topos, for predicates given as subobjects, the same are
`force_translate_of_geom`, `le_force_translate_of_pos` and, for sentences,
`sentence_translate_of_geom`, via `translateInterp`. The standard name for the
first class is *coherent*; we say geometric, as the Lean name `IsGeom` does.)
Consequences: dependences between geometric statements travel (`dependence_carried`,
p. 171's `p ⇒ q = M` carried across); absolutely true positive sentences stay
absolutely true (`sentence_carried_of_pos`), so "all `A` are `B`" for geometric
`A` and `B`, Badiou's man and mortals (p. 172), survives any translation; and
translation is functorial on objects (`translate_id`, `translate_comp`), so a
chain of changes of world composes.

**Finding 68: denials, double denials and infinite "for all" do not travel.**
Two small translations and a remark show that nothing more can be said.

- *A chain into a classical world* (`chainHom : {0 < m < M} → Set Bool`,
  `m ↦ {true}`). In the chain a proposition `R` of degree `m` has the reverse
  `0`, so "not `R`" holds nowhere. After translation `R` holds at `true` and
  "not `R`" at `false`: "not" *gains* (`neg_not_kept`, a strict inequality).
  "Not not `R`" is absolutely true in the chain, since the reverse of `0` is
  `M`, but holds only at `true` after translation (`double_neg_truth_lost`):
  something absolutely true is no longer, and the inequality of the positive
  case is reversed.
- *An infinite chain into the two-valued world* (`finiteHom : ℕ∞ᵒᵈ → Prop`,
  `x ↦ (x ≠ µ)`), which is a *point* of the chain, so a truth in Book VI's
  sense. For the countable object with all elements fully existing and fully
  distinct and the predicate "`n` is large" of degree `n`, "every `n` is large"
  has the value `µ` in the chain (the meet of the degrees is the point at
  infinity, `forall_not_kept`), while through the point every instance is true.
  A truth affirms every instance and not the universal statement. This is not a
  defect of the example but of the notion: Book VI's definition of a point
  preserves `∩` and `Σ` only, which makes a point a model of the geometric
  fragment and no more.
- *"Implies".* "`R` implies `S`", both atomic, is carried one way for any `g`,
  and with equality iff `g(a ⇨ b) = g a ⇨ g b` (`PreservesLogic.map_himp`).

This follows from Badiou's own definition of the reverse (p. 168): the reverse
of a degree depends on all the degrees there are, so it is world-relative. A
world with more places has more ways for a predicate to fail, so a denial can
gain content and a double denial can lose it.

**Finding 69: a translation keeps the whole logic exactly when it is an open
map, and every translation out of a classical world is one.** `g` keeps the
whole logic (`PreservesLogic g`) when for every object, interpretation and
formula the translated value is `g` of the old one. This holds exactly when `g`
is a complete Heyting homomorphism, preserving also dependence `⇨` and arbitrary
meets (`preservesLogic_iff`; `evalR_translate_of_completeHeyting` is the easy
direction). The hard direction uses two witnesses: "`R` implies `S`" on the
one-element object forces `g(a ⇨ b) = g a ⇨ g b` (`PreservesLogic.map_himp`), and
"for all `x`, `R(x)`" on the object `discreteFull T₂ ι` (all elements fully
existing, distinct elements fully distinct), with `R(i)` of degree `x_i`, forces
`g(⨅ x_i) = ⨅ g(x_i)` (`PreservesLogic.map_iInf`). A complete Heyting
homomorphism is, by the standard definition (nLab, "open morphism"), the frame
homomorphism of an *open* map of locales; we cite that equivalence and do not
formalize it. So a change of world loses nothing precisely when it is an open
map. And **out of a classical world nothing is lost**
(`isCompleteHeyting_of_boolean`): if `T₂` is a complete Boolean algebra, every
frame homomorphism out of it preserves complements, `a ⇨ b` is `¬a ∪ b`, and
"for all" is "not, for some, not". The losses of Finding 68 need a non-Boolean
world. A bare set, with the two-element transcendental, can be read in every
world without loss.

**Finding 70: the invariants travel, the present does not.** Let `x` be a point
of `T₁` and `carry g x = x ∘ g` its image. The *stalk* of an object at a point
`y` is the set of elements that exist at `y`, identified when `y` affirms their
identity (`Stalk`). The stalk of the translated object at `x` is the stalk of
the new object at the carried truth (`stalk_translate`, `identified_iff`), by
definition. The carried truth decides geometric statements as the old truth
decides their translations (`stalk_geom`), and the implication from left to
right holds for positive ones (`stalk_pos`); these are Finding 67 read at a
point. And along the translation of the two-place world `Opens Bool` into the
three-place world `Opens (Fin 3)` of Section 15.5, for every object of the
three-place world and every geometric statement about it, the carried truth
decides exactly as the old truth decides the translation, while
`no_resurrection_into_three_places` still holds: no body of the new world can
treat it (`invariants_travel_but_not_the_present`). This refines Findings 59 and
60. Badiou's "no truth is lost" is true in the sense in which invariants,
read as geometric content, cross every change of world; his claim that only an
act suspends the consequences is false in the sense in which the present, the
negative content and the infinite universal content are decided by the new
logic. The word "act" remains outside the model.

**What it means.** An invariant that *asserts* (equality, confidence, will and
terror as predicates of the elements) is portable, and one that asserts by
*excluding* is not; we do not claim that Badiou's political invariants are of
one kind or the other, only that the model draws the line there. The loss is an
intuitionistic phenomenon: if the new world is classical every translation out
of it is open, so the only way to lose a truth by a change of logic is for the
new logic to be non-Boolean.

**Not done.** That a statement carried by every translation is equivalent to a
geometric one; the many-sorted version (it should go through the same way); that
`translate` extends to a functor agreeing with the inverse image of sheaves
(cited from Fourman and Scott); the identification of complete Heyting
homomorphisms with open locale maps (cited); restriction to a region
`a ↦ a ∩ p` as an example; the opposite direction of translation `T₁ → T₂`; and
any real example (Spartacus, Archimedes) rather than abstract translations.

### 15.8 What it means

The syntax of Book I is exact: every claim Badiou makes about how his
formulas are built, what lies above and below their bars, and in what order
the figures presuppose one another, checks out. The semantics is where the
interest lies, and it says three things.

First, the reactive and obscure subjects only make sense as relations to the
*passage* between two states of a world. Negating the trace has content
before the event and none after it. This is the same lesson as Book V's
Finding 12, now for the subject: the figures of reaction and obscurantism
are defined by their relation to a change, not by a position inside a world.

Second, the traces of the truth procedures, read inside one world, are empty
or impossible, and read across an event they are all Book V's
absolutization of an inexistent. The typology of truths is, formally, one
structure with four names.

Third, and most consequentially, under the postulate of materialism the body
plays no formal role in what a subject can do. Which points get treated is
decided by the transcendental. Badiou's rhetoric of the body, of
organization, discipline and "specialized detachments" (p. 68), has no
formal counterpart. Either the postulate must be weakened (the split of the
postulate proposed by Veilahti is the natural test), or the definition of the
body must be changed so that it is not automatically saturated by the
localizations of `ε`, or one accepts that what a body *can* do is decided by
its world, and that Book I's growing body describes something, perhaps a
passage between worlds, that the formalism does not yet capture. The result
also gives a sharp form to Badiou's remark that truths are rare (p. 491): in
Boolean power-set worlds with three or more atoms, a principal point is never
treated by any materialist body.

---

# Part III. Synthesis

## 16. Appear identical, are identical: the recurring problem

### 16.1 Two identities

From the first page of the Greater Logic, Badiou works with two notions of
identity and insists on their difference.

- **Identity in being** is set-theoretic and all-or-nothing. By the axiom of
  extensionality, "the slightest local difference—for example one which
  concerns a single element amid an infinity of others—entails an absolute
  global difference" (p. 155). Two beings are either the same or not.
- **Identity in appearing** is graded. `Id(x, y)` measures "the extent to
  which, in terms of the logic of the world, we can say that the multiples α
  and β appear identical" (p. 156). Two beings can be more or less
  identical, and even *maximally* identical in a world without being the
  same being.

The atom sits exactly on the border. It is the "one" of appearing, and every
element prescribes one, but distinct elements can prescribe the same one.
Badiou states this clearly and more than once:

> "an atom of appearing can be an ontologically multiple phenomenal
> component." (p. 216)

> "two individuals of this group can perfectly well prescribe the same atom,
> provided that both are typical or generic anarchists, and are thus, in what
> concerns the political appearing of the groups in the demonstration,
> perfectly identical." (p. 251)

> "We must be on guard here against the ontological amphiboly, the double
> reference of the letters 'a' and 'b'." (p. 258)

The "ontological amphiboly" is Badiou's name for the danger: a letter such as
`a` can refer to an element (a being) or to the atom it prescribes (a unit of
appearing), and an equation `a = b` means something different in each case.

### 16.2 Where the amphiboly is not avoided

The table lists every passage we found in which the text moves from identity
of atoms to identity of elements, alongside the passages where Badiou keeps
them apart. The pattern is clear: he keeps them apart when he is *defining*
things and discussing examples, and conflates them when he is *proving*
uniqueness.

| Page | What the text says | Keeps the distinction? | Result |
|------|--------------------|------------------------|--------|
| 216 | An atom "can be an ontologically multiple phenomenal component" | Yes | — |
| 243 | Every compatible part "possesses a unique envelope" | No | Remark R2 |
| 250 | A real atom has "a single a ∈ A" prescribing it | No | Finding 4 |
| 251 | Two elements "can perfectly well prescribe the same atom" | Yes | — |
| 252 | Proof of P.2 ends "a(x) = b(x), or a = b" | No | Remark R1 |
| 258–259 | "We must be on guard here against the ontological amphiboly" | Yes | Finding 6 (`<` a preorder) |
| 294–295 | "there always exists only one element ε"; `F_A` is a sheaf | No | Findings 1, 2 |
| 295 | "A world … is a Grothendieck topos" | Only on the sheaf reading | Finding 11 (the objects-and-relations reading) |
| 323–324 | "there exists a single element of this object which inexists" | No | Finding 9 |
| 342 | Inexistents are "transcendentally identical", so `ρ(Ø_A) = Ø_B` | No | Remark R3 |
| 349 | "c and d appear identical. Uniqueness is thereby demonstrated." | No | Finding 9 |
| 395 | "another element … comes to occupy the position of the inexistent" | No | Finding 15 |
| 486 | "by dint of anti-symmetry, allows us to conclude that x = ε" | No | Finding 17, Remark R6 |
| 488 | The organ is "the envelope", "to the extent that it is distinct from ε" | No | Finding 18 |

### 16.3 Why it keeps happening

Three features of the text make the slide easy.

**Notation.** Badiou writes the atom prescribed by `a` as `a(x)`, with the
same letter, and writes `a ⌠ p` both for an atom (a function) and for "the"
element that realizes it. The notation `ρ(a ⌠ p)` in the definition of a
relation (p. 337) applies a function on elements to an atom, which only
makes sense after choosing an element. Each of these is harmless when the
element is unique, and misleading when it is not.

**The habit of ontology.** In set theory, the identity of elements is
extensional and absolute. A reader trained there, and Badiou is the author of
*Being and Event*, naturally reads "`a = b`" as identity of beings. The
Greater Logic asks the reader to keep a second, weaker identity in mind at
every step, and the habit of the first reasserts itself whenever a proof
reaches an equation.

**The rhetoric of the postulate.** The postulate of materialism is
introduced as a suture of the One of appearing to the One of being: "There
where the one appears, the One is" (p. 219), "At the point of a real atom,
being and appearing conjoin under the sign of the One" (p. 250). The
formulas suggest a one-to-one correspondence. What the postulate actually
says, and all that p. 251 allows it to say, is that the correspondence is
onto.

### 16.4 Why a proof assistant finds every instance

In Lean, equality means identity of the things themselves: `a = b` for
elements is identity of beings, and nothing else. The atom prescribed by `a`
is a different kind of thing, a function `A → T` written `atomOf a`, and the
equation `atomOf a = atomOf b` cannot be confused with `a = b` because the
two do not even have the same type. Any step from the first to the second
must be justified, and there is no justification. So every proof that relies
on the slide simply fails to compile, and every false uniqueness claim admits
a counterexample of the same shape: two elements that appear identical.

The twins (Section 3) are the smallest such shape, and they suffice for
Findings 1, 17 and 18. Adding a second inexistent element to an object
suffices for Findings 9 and 15, and for the negative half of Finding 11.

### 16.5 Three ways out

1. **Work up to atoms.** Replace each uniqueness claim by uniqueness up to
   prescribing the same atom, or, equivalently, quotient each object by
   "prescribes the same atom". Every claim then becomes true: the gluing
   theorem (`complete_form`), the null atom (`inexistent_atom`), the topos
   theorem (`Repair.lean`, `Completion.lean`), formula 8 (`body_max_atom`)
   and the organ (`TreatsPoint`); for Book I's present it is Finding 62
   (`treatsR_iff`), and Finding 61 shows what the literal reading costs. The
   cost is that the theory then speaks
   about atoms, units of appearing, rather than about beings, at exactly the
   points where Badiou wanted to "reascend" from appearing to being.
2. **Strengthen the postulate.** Require every atom to be prescribed by
   *exactly one* element (Section 17.2). Every uniqueness claim then becomes
   true as stated. The cost is p. 251: no two distinct beings could ever
   appear perfectly identical in any world.
3. **Accept non-uniqueness.** Keep Badiou's definitions and his statements,
   but read "the" as "a": a gluing element, a proper inexistent, an organ.
   This is consistent but loses the destruction theorem (Finding 15) and the
   well-definedness of the organ, and makes "A world is a topos" false if
   the world's morphisms are taken to be Badiou's relations.

Of these, the first is mathematically standard and philosophically closest
to Badiou's stated doctrine. Section 18 argues that it also has a
philosophical content of its own.

### 16.6 What the amphiboly means philosophically

Badiou knows the problem in another form. In Book IV he praises Leibniz's
analysis of the world but rejects his "desperate retention of the power of
the One", both "from below, in the thesis of the pure monadic simplicity of
beings" and "from above" in God (p. 329). One of Leibniz's signature theses is
the *identity of indiscernibles*: two beings that cannot be told apart are
one. The strict reading of the postulate is exactly a world-relative identity
of indiscernibles: beings indiscernible in a world's appearing are the same
being. Badiou's stated doctrine on p. 251 rejects it. His uniqueness proofs
quietly assume it. The formalization thus finds a residue of Leibniz at the
very place where Badiou thought he had left Leibniz behind.

The non-uniqueness that Lean insists on is not a defect of the theory. It is
what makes being genuinely more than appearing. Badiou says elsewhere that
"the multiple must not be conveyed in full by its appearance. There is a
reserve of being which, subtracted from appearance, traces within this
appearance the fact that it is always contingent for such a being to appear
there" (p. 322). The twins are the simplest form of that reserve: two beings,
one appearance. A world's logic determines its beings only up to what it can
tell apart, and the remainder is precisely the gap between ontology and
onto-logy that Badiou set out to think. Taken seriously, the amphiboly is not
a mistake to be patched but a thesis: **appearing determines being only up
to indiscernibility, and every "synthesis in being" that appearing
guarantees is a synthesis up to indiscernibles.**

---

## 17. Interpretive choices and how much depends on them

### 17.1 The choices

Lean checks that conclusions follow from definitions. It cannot check that
the definitions mean what Badiou means. This table lists every place where
the translation needed a judgment call, the alternatives, and which findings
depend on the choice.

| Choice | Our reading | Alternative | Findings affected |
|--------|-------------|-------------|-------------------|
| Transcendental | A frame (complete Heyting algebra) | None; Badiou's axioms are exactly the frame axioms | None |
| "Real atom" (p. 250) | Prescribed by *some* element | Prescribed by a *unique* element, as worded | See 17.2. Under the alternative, Findings 1, 9, 11 and 15 disappear and p. 251 becomes false. |
| `b = a ⌠ p` (p. 254), `ρ(a ⌠ p) = ρ(a) ⌠ p` (p. 337) | Statements about atoms: any element realizing the left side is sent to one realizing the right | A *chosen* element `a ⌠ p` | Under the alternative one needs a choice function Badiou never specifies. Findings 1, 9 and 11 do not depend on this; Finding 10 does. |
| "Element" in "only one element ε" (p. 294), "the proper inexistent" (p. 324) | An element of the underlying set | An atom, i.e. an element up to "appears identical" | Under the alternative, Findings 1 and 9 become correct statements, which we prove (`complete_form`, `inexistent_atom`). But the alternative contradicts p. 349, where Badiou argues from atom equality to element uniqueness. |
| The category of p. 295 | Sheaves on `T` with sheaf morphisms, as p. 295 words it | Objects with Book IV relations as morphisms | On the text's wording the topos claim is true once the sheaf of Finding 2 is repaired. Under the alternative it is false with the existence reading of the postulate and true with the strict one or up to atoms (Section 11.2, all four readings proved). |
| World (Book IV §1) | Transitive set closed under `⋃` and `P` | A model of ZFC, or a `V_κ` | Badiou states only the closure conditions, so we use them. Nothing in Finding 7 depends on this. |
| "Inaccessible" (pp. 334, 581) | Badiou's dictionary definition: not reached from a smaller cardinal by union or power set, so an infinite strong limit, with `ℵ₀` included | The textbook notion: uncountable, regular, strong limit | Under the textbook notion `V_(ω+ω)` refutes Statement 40. Under Badiou's own notion it does not, but the world `H` does (Finding 7, Section 9.3). The finding holds on both readings. |
| Site (p. 366) | An object with a designated element playing the role of `A ∈ A` | Literal self-membership | The literal reading is impossible in ZF, as Badiou says (p. 391). No finding depends on this choice. |
| Event (p. 394) | A passage between two indexings of the same multiple (Section 12.2) | One indexing, as the table literally reads | Under the alternative there are no events (Finding 12). Findings 15 and 16 concern the two-indexing reading, which p. 484 supports. |
| Point in Book VII (p. 487) | Any monotone map sending `M` to 1 (`PointLike`) | Book VI's points (frame homomorphisms) | Book VI points are such maps (`Point.toPointLike`), so every Book VII result applies to them. The counterexamples use the identity point, which is a Book VI point on `{0, 1}`. |
| Present (pp. 52, 453, 592) | The set of points the body treats | The predicate `π = ε → ( )` of p. 453 | Under the alternative the present is just existence (Finding 27). Finding 29 concerns our reading. |
| `⇒` and `¬` in the mathemes (Book I) | The Greater Logic's dependence and reverse; bar, erasure and extinction left arbitrary | Sui generis operations | Finding 28 holds for our reading and every choice of the other three operations. Badiou calls the mathemes "sui generis" (p. 389). |
| "Every atom is real" (p. 250) | Existence only: the map `a ↦ Id(a, ·)` is onto (`Materialist`) | Existence and uniqueness (`StrictMaterialist`), as Destivère asks (pp. 534–535) | Finding 61 (the present is `treatable ∧ NoClone` under existence); under the alternative Finding 29's one bit disappears. Finding 62 shows the repaired reading of "other than `ε`" removes the dependence. |
| An invariant (pp. 76, 521) | A geometric statement: built from atomic predicates by "and", "or" and "there exists" | No definition in the text; alternatives: also negative clauses | Findings 67, 68 and 70. Under a reading with negative clauses invariants do not travel (Finding 68). The converse (only geometric statements travel) is unproved. |
| `⇒`, the trace and "change of world" (pp. 65–72) | `⇒` is the forcing relation of the vendored library; the trace is a condition; a change of world is a frame homomorphism `T₂ → T₁` | Book V's trace picture alone; no map between worlds | Findings 56–60 are about this reading. The text names the mathematics (Gödel, Cohen, p. 357) but never forcing, and gives no map between worlds. |
| Condition 3 for a truth (p. 491) | "Enough elements … incorporated" means some *existing* incorporated element other than `ε` | Any incorporated element other than `ε` | The alternative is empty, because every inexistent element is incorporated (Finding 32). Our reading is the charitable one. |
| "To live" (p. 508) | To be an active element of the body for some point it treats (`Lives`) | No formal definition; the passage is not technical | Our definition paraphrases p. 508. The results in Section 14.6 are about this paraphrase, not about a definition Badiou gives. |

Findings 3, 5, 7, 13, 14, 16 and 19–23 do not depend on the reading of
"real atom". Findings 1, 2, 4, 6, 9, 11 (in its negative half), 15, 17 and
18 depend on it, and on
nothing else: they all assume that Badiou's word "element" means an element,
and that two elements may prescribe one atom, as p. 251 says.

### 17.2 Testing the literal reading of "real atom"

The most consequential choice is the second row. `Strict.lean` formalizes
the literal reading, the **strict postulate**: every atom is prescribed by
*exactly one* element. Under it:

- elements that appear identical are equal (`strict_injective`,
  `strict_eq_iff`);
- the gluing element of the complete form of the onto-logy of worlds is
  unique (`strict_complete_form_unique`), so Finding 1 disappears;
- the proper inexistent is unique (`strict_inexistent_unique`), so Finding 9
  disappears;
- the one-point inexistent object is initial among strict objects
  (`strict_initial`), and objects with relations form a Grothendieck topos
  (`StrictWorld.isGrothendieckTopos`), so Finding 11 disappears entirely;
- an event destroys something (`IsEvent.destruction_of_strict`), so
  Finding 15 disappears;
- `<` becomes antisymmetric on elements, restriction in the transcendental
  functor becomes a function, and envelopes become unique, so Findings 2, 6,
  17 and 18 disappear too. These follow at once from `strict_injective` and
  are not stated separately in Lean.

So there is a consistent reading under which Badiou's uniqueness claims are
true. Its price is the denial of his own remark on p. 251. Under the strict
postulate no two distinct elements can appear absolutely identical in any
world, and his two typical anarchists, or his two foreground columns,
become impossible.

The precise verdict is therefore that Badiou's text is **inconsistent
between p. 251 and pp. 294, 324, 342, 349, 395 and 486**. Either reading of
the postulate makes one half of the book wrong. The existence reading keeps
Book III and its examples intact and makes the uniqueness claims false. The
strict reading makes the uniqueness claims true and contradicts p. 251.
Lean checks both branches. Finding 16, the death of the site, survives both.

---

## 18. Philosophical implications

**1. The mathematics is mostly sound, and its errors are concentrated.**
Badiou asked the Greater Logic to be read with "a more vigilant tracking of
consecutions" (p. 39). Read that way, most of it holds: Book II, atomic
logic, real synthesis, relations, universal exposure, points and most of the
theory of the body are correct, often in Badiou's own words. In the Greater
Logic and its sequels, outside a few separate issues (the tensed example,
Finding 23, and the size of worlds, Finding 7), the failures cluster at one conceptual point. In Book V
and Book I a second pattern appears: concepts that only make sense across
two states of a world are written as if inside one (Findings 12, 28, 30).
A third pattern runs through Books I and VII: the postulate of materialism
fills every body with elements of every degree, so that what a body can do
is settled by the transcendental (Findings 29 and 34). That is a good outcome for a philosophical text of
this ambition, and it makes the remaining problems easy to state.

**2. The postulate of materialism is a completeness axiom.** It does no work
in the logic of appearing (Findings 3 and 8). It does not create the
structure of a sheaf; that structure exists for every `T`-set. Its single
role is to guarantee that every unit of appearing is realized by a being,
and in the language of sheaf theory that is exactly completeness. Badiou's
"speculative decision, for which there is no transcendental deduction"
(p. 219) is thus a decision of a familiar and well-understood kind.
`Completion.lean` adds a converse with real philosophical bite: for every
consistent structure of appearing (every sheaf on `T`) there exist beings
that realize it in a materialist object. Materialism is not only consistent;
it is always available.

**3. Being exceeds appearing at the atom.** Section 16.6 argued that the
recurring error, read the other way, is a thesis: appearing determines being
only up to indiscernibility. Badiou's own doctrine of the reserve of being
(p. 322) and his rejection of Leibniz's One (p. 329) both favour accepting
this thesis rather than the strict postulate that would remove it.

**4. The topos claim is true as Badiou words it.** On p. 295 the category of
a world is "the category of all the sheaves" on its transcendental, and
with the sheaf of atoms in place of Badiou's ill-defined `F_A` (Finding 2)
that category is the topos of sheaves on `T`, on a site whose covers are
exactly his territories (Section 11). Read as a claim about objects and
relations, it is the Fourman–Scott theorem that Badiou cites, with the
postulate of materialism as its completeness hypothesis: true under the
strict postulate or up to atoms, false under the existence reading that
p. 251 requires. The "Grothendieck event" under whose condition Badiou
places the book is vindicated, with one clarification the formalization
makes precise: the topos is the topos of appearing, of what can be
distinguished in a world, not of beings, and the postulate of materialism
is what guarantees that every object of it is realized by beings.

**5. Change is more graded, and destruction less necessary, than Badiou
says.** The event becomes a coherent notion only as a passage between two
states of a world, which Badiou describes in words but not in his formulas.
In that reading, "creation requires destruction" holds only if the
inexistent is unique, which brings the amphiboly back at the heart of the
theory of change, and even then what dies may be only the site. Partial
sublation suggests a continuum of changes between fact and event.

**6. Worlds are infinite, but not always "inaccessible".** Badiou's
argument against finitude works, and so does the part of his
inaccessibility argument that concerns the elements of a world: none of
them, nor their unions or power sets, reaches the size of the world. That
is what his gloss on "operational immanence" (p. 334) needs. But the size
of the world itself can be reached from a smaller cardinal, even in his own
weak sense of "inaccessible" (Section 9.3): a world can exceed all of its
beings by more than one power-set step. His remark that the size of a
world is "gigantic" and "indemonstrable" fits only the textbook notion
(Remark R7). The second thesis of materialism, which he derives from the
size of worlds, holds anyway, for logical reasons independent of size: the
universal exponent of a relation is its own source. And the closure of
worlds, which his proof does need, is too weak to give products, at any
uncountable size (Section 10.5, Finding 50).

**7. Decision lives in continua.** The worlds with as many points as degrees
are the continuously graded ones such as `[0, 1]`, not Boolean ones. If
points are decisions, a world rich in nuance is a world rich in possible
decisions, which sits uneasily with the book's association of nuance with
democratic materialism and of decision with the Two.

**8. The subject is decided by the world.** Book I's syntax is exact, but
its semantics moves the weight of subjectivity from the body to the world.
Reaction and obscurantism exist only as relations to a passage between
states of a world (Finding 28), the four truth procedures share one formal
trace (Finding 30), and under the postulate the points a body can treat are
fixed by the transcendental (Finding 29). The five conditions for a truth
(p. 491) confirm this: under the postulate, the three of them that concern
the body depend only on the transcendental and the point, and whether a
given element "lives", in the sense of the Conclusion, depends only on how
intensely it appears (Section 14.6). The Conclusion's promise that "To live
is possible" (p. 514) becomes a claim about which transcendentals our worlds
have, and it fails for every classical world but one and for every linear
world whose maximum is a limit (Finding 34). In general it fails wherever
the maximum has no immediate predecessor or three of them, which includes
the regions of the line and the plane (Finding 51). Badiou's theory of
organization, the claim that "the incorporation into the True is a question
of organization" (p. 40), has as yet no formal counterpart. This is the
most serious open problem the formalization raises for the book's
philosophy.

**9. What formalization can and cannot do for philosophy.** The proof
assistant did not decide any philosophical question. It decided which of
Badiou's sentences follow from which of his definitions, located every place
where a definition had to be interpreted, and produced, for each failure,
both a counterexample and the nearest true statement. That turned a diffuse
worry (Veilahti's, among others) into a precise list, and turned a set of
apparently scattered errors into a single question that the philosophy must
answer: are beings that appear identical in a world one being or several?
Badiou answers "several" on p. 251, and the rest of the book should be read,
and repaired, in that light.

---

## 19. Open problems and conclusion

### 19.1 What remains to be done

1. **Make the body matter.** First answer (Section 15.6, Finding 63):
   weakening existence makes the body matter in both directions, but only
   through the way the object is presented, since every `T`-set is
   isomorphic in the world to a materialist one. So the definition of the
   body has to change, not the postulate. What a new definition would be is
   open.
2. **The internal logic of the topos.** The equivalence of Section 11.3 is
   a Mathlib equivalence of categories, the points of the topos are Book
   VI's points (Section 13.5), and the subobject classifier is the
   transcendental, with conjunction, union, dependence and reverse as the
   connectives (Section 11.5), the quantifiers as adjoints (Section 11.6),
   every first-order formula by Kripke–Joyal forcing (Section 11.7), and
   equality as `Id` (Section 11.8); global truth values and degrees are
   isomorphic as orders; and formulas over several objects express
   relations, which are exactly the world's total functional predicates
   (Section 11.9). This line is complete. What it leaves is a general
   theorem, not needed for Badiou: that in every topos maps are the
   functional relations, which we prove directly for Badiou's objects.
3. **The set-theoretic half of universal exposure.** Done (Section 10.5,
   Finding 50): the graph `F_ρ` need not belong to a closed world, even of
   inaccessible size; separation is automatic, and pairing must be added.
   Left open, and only argued: the countable case, where the hereditarily
   finite sets have pairs.
4. **Split the postulate.** Done at the level of objects (Section 15.6,
   Findings 61–65): Veilahti's two halves both hold in Badiou's format, and
   the cut that bites is existence against uniqueness; Book I needs
   uniqueness only for the trace. Open: Book I over a non-localic world, a
   new formalization of Books III and VI over a general site, and Veilahti's
   text itself, which we could not read (Section 15.6).
5. **A graded theory of change.** Develop the two-parameter typology
   suggested by partial sublation (Section 12.4).
6. **Resurrection and truths across worlds.** Done on our own reading
   (Section 15.5, Findings 56–60): truths as points of the world of
   conditions, worlds related by frame homomorphisms. What stays open is
   whether Badiou's text supports that reading, and an ethics of acts that
   the model cannot see. Section 15.7 gives a partial answer for the
   "egalitarian invariants" of p. 76, read as geometric statements (Findings
   66–70); open are the converse (that only geometric statements are carried
   by every change of world), the many-sorted and functorial versions, and
   real examples.
7. **Which transcendentals admit a truth?** Done (Finding 51, Section
   14.5): a point is treatable iff its non-maximal affirmations lie under
   one affirmed coatom; no coatom or three coatoms rule out a truth in every
   world; finite worlds admit one iff they have an intermediate degree and
   at most two coatoms; `T₁` spaces iff they have two points. Completed by
   Findings 71–74: with no hypothesis on the frame, a world admits a truth
   iff it has an isolated maximum over a point or two coatoms that cover.
   Open: the single theorem for `Π i, Fin (n i)` and the topological reading.

### 19.2 Conclusion

*Logics of Worlds* makes a strong claim for a philosophical book: that its
theory of appearing is a piece of mathematics, with definitions, axioms and
proofs. We took that claim at its word and checked the mathematics by
machine. The claim survives. The transcendental is a frame, atomic logic and
real synthesis are correct, relations are universally exposed (trivially, in
every world), points form a
space, and once Badiou's sheaf is replaced by the sheaf of atoms, a world
is, as he says, a Grothendieck topos.

The errors are real, and some sit at the book's most quoted moments: the
uniqueness of the gluing element, the proper inexistent, the necessity of
destruction, the organ, and the promise that some truths are always
possible. But nearly all of them are one
error, the passage from "appear identical" to "are identical", which Badiou
names, warns against, and then commits whenever a proof needs a unique
element. Repairing it is not hard, and the repaired theory is both standard
mathematics and, we have argued, better philosophy: it says that being
exceeds appearing even at the level of the atom, which is what a materialism
of the multiple should say.

One problem is harder. The formal theory of the subject, read through the
later books, assigns what a subject can do to its world rather than to its
body (Finding 29). Badiou's materialist dialectic stakes everything on
bodies that organize themselves to treat points. As the formalism stands, a
body under the postulate of materialism already contains everything it
could need, and what it treats is decided by the transcendental. Giving the
body real work to do, by weakening the postulate or redefining the body, is
the main open question this formalization leaves for the philosophy.

---

# Part IV. The mathematics of *Being and Event*

*Logics of Worlds* is the second volume of *Being and Event*, and its
Greater Logic presupposes the ontology of the first volume: worlds are sets
(Section 9), the site and the event are defined against the axiom of
foundation (Section 12), and Book I's truths are, in the end, generic
subsets (Section 15.5). We therefore also checked the mathematics of the
first volume. Page numbers in this part refer to Alain Badiou, *Being and
Event*, trans. Oliver Feltham (London: Continuum, 2005). The Lean files are
in the separate library `BeingAndEvent/` of the same repository. Mathlib's
`ZFSet`, a model of ZFC with foundation and choice built inside Lean, plays
the role of "the ontological situation".

The findings of this part continue the paper's numbering (Findings 35–47).
Sections 26 and 27, on forcing, rest on a forcing library written by
Chucheng Xiang, credited in Section 26.

## 20. The thesis "mathematics is ontology", and what can be checked

**What Badiou says.** The founding claim of *Being and Event* is that
"mathematics is ontology" (p. 4), the science of being qua being. The
argument, assembled from the Introduction and Meditations 1–5, runs as
follows.

1. **The one is not.** Unity is never given. It is the result of an
   operation, the "count-as-one". The meditations begin from the decision
   that "the one is not" (p. 23).
2. So being, prior to any count, is pure multiplicity: multiples of
   multiples, with no atoms of unity at the bottom. What is at the bottom is
   nothing, the void.
3. A discourse on being qua being must therefore speak of multiples without
   ever defining "the multiple" as a kind of one. Axiomatic set theory does
   exactly this. It never says what a set is, it has a single primitive
   relation (`∈`), and the only thing whose existence it asserts outright,
   apart from infinity, is the empty set.
4. So set theory, and mathematics as built on it, *is* the discourse of
   being qua being, and the empty set's name is "the proper name of being"
   (p. 59).

**What can and cannot be checked.** Step 4 identifies a formal theory with
"being". That identification is not a sentence of the theory, so no proof
assistant can prove or refute it, and Badiou says so himself: "The thesis
'ontology = mathematics' is meta-ontological: this excludes it being
mathematical, or ontological" (p. 13). What the thesis does commit him to is
that every ontological claim in the book is backed by a theorem of set
theory. That is checkable, and it is what this part checks, meditation by
meditation, from the void (Meditation 4) to the names of the generic
extension (Meditation 34). Most of it holds exactly as stated. Four claims do
not hold as written, and one of them, Badiou's statement of Easton's
theorem, understates his own thesis.

## 21. The void, the excess of the state, and nature (Meditations 3–12)

### 21.1 The void (`Void.lean`)

**What Badiou says.** The axiom of the void is the "existence of an
inexistent", and on its uniqueness he takes a stand against the
mathematicians, who derive it from the axiom of extensionality: "the unicity
of the void-set is immediate because nothing differentiates it, not because
its difference can be attested" (p. 68). On separation (Meditation 3),
language "cannot, alone, institute the existence of the pure multiple"
(p. 48): a property separates a part only from a multiple already given.

**What the formalization confirms.** Any two multiples with no elements are
equal (`void_unique`). The void is included in every multiple and is the
only multiple with that property (`void_subset`, `eq_void_of_subset_all`).
Separation applied to any `α` with the property `β ∉ β` gives a part,
`russellPart α`, that is never an element of `α` (`russellPart_notMem`), so
there is no set of all sets (`no_universal_multiple`) and no set is exactly
`{x | x ∉ x}` (`no_russell_multiple`).

**What it means.** The Lean proof of uniqueness is the extensionality proof,
the only proof there is. But it bears Badiou out in a precise sense. When
both sets are empty, extensionality is applied vacuously: no element is
ever inspected, so no difference is "attested". His philosophical reading
and the mathematicians' proof coincide formally.

### 21.2 Belonging, inclusion and the point of excess (`Excess.lean`)

**What Badiou says.** Presentation is belonging (`∈`), representation is
inclusion (`⊆`), and the *state* of a situation counts its parts, the power
set. His typology:

> "I will call normal a term which is both presented and represented. I
> will call excrescence a term which is represented but not presented.
> Finally, I will term singular a term which is presented but not
> represented." (p. 99)

The theorem of the point of excess (pp. 84–85) says that every multiple has
at least one part that is not an element of it: "Inclusion is in
irremediable excess of belonging." His proof separates the "ordinary"
elements of `α` (those with `β ∉ β`) and runs Russell's argument. He calls
the self-belonging multiples "evental", anticipating Meditation 17.

**What the formalization confirms.** The typology is defined (`Normal`,
`Singular`, `Excrescent`, `normal_or_singular`). Every `α` has an
excrescence, namely `russellPart α` (`point_of_excess`); this is Badiou's
proof, and like his it uses separation only. The state is never included in
the situation (`state_not_subset`), and `|α| < |𝒫 α|` for every set
(`card_lt_card_state`, Cantor).

**Finding 39: the point of excess does not depend on foundation**
(observation). In ZF with foundation, no multiple belongs to itself, so the
"ordinary" part of `α` is `α` itself (`russellPart_eq_self`), and `α` is an
excrescence of itself (`self_excrescent`). Badiou's proof is more general
than it needs to be, and the generality matters for his argument. Because it
uses only separation, the excess of the state over the situation holds even
in set theories *without* foundation, where self-belonging "events" can
exist. So the two pillars of his later argument, the excess of the state and
the ontological prohibition of the event (Meditation 18), are logically
independent: the state exceeds the situation whether or not events are
admitted into being.

### 21.3 Nature (`Nature.lean`)

**What Badiou says.** A situation is *normal* when all its terms are normal,
and a multiple is *natural* when it is normal and all its terms are normal
too. Natural multiples are the von Neumann ordinals: "An ordinal is thus a
multiple of multiples which are themselves ordinals" (p. 133). Ordinals are
totally ordered by belonging, "Nature does not know any independence"
(p. 136), and by the Burali-Forti argument "Nature has no sayable being.
There are only some natural beings" (p. 140).

**What the formalization confirms.** All of it, as stated. Normal
situations are exactly transitive sets (`normalSituation_iff_isTransitive`);
Badiou's natural multiples are exactly Mathlib's ordinals
(`natural_iff_isOrdinal`); ordinals are comparable (`natural_trichotomy`)
and well-ordered (`natural_minimal`); every non-empty ordinal presents the
void (`Natural.void_mem`); and no set contains every natural multiple
(`nature_does_not_exist`), by Badiou's own proof on p. 140, line by line.

## 22. Infinity as a second decision (Meditations 13–15, `Infinity.lean`)

**What Badiou says.** Until infinity, the void is "the only existential Idea
which we have retained", and everything else is admitted "in conformity with
the constructive Ideas" (p. 152). Infinity needs a new decision: "there
exists a limit ordinal. This 'there exists', the first pronounced by us
since the assertion of the existence of the name of the void, is the second
existential seal" (p. 156). Yet "although there are two existential axioms,
there are not two Principles" (p. 157): the limit ordinal is woven from the
void too.

**What the formalization confirms.** The claim to test is that the void and
the constructive axioms cannot produce infinity. The axiom of infinity in
Badiou's form holds in `ZFSet` (`exists_limit`). The hereditarily finite
multiples (`HF`) contain the void and are closed under every constructive
Idea: pairing, union, power set, separation and replacement (`hf_powerset`,
`hf_replacement` and their companions). No limit ordinal is hereditarily
finite (`not_hf_of_limit`). So the universe built from the void by the
constructive axioms alone contains no limit ordinal, and infinity really is
a second decision. (Precisely: the hereditarily finite sets satisfy every
axiom except infinity, which is what makes infinity independent of the
others. The closure properties are proved; the independence metatheorem
itself is not stated as a formal result.) Badiou's "not two Principles" is
visible in the proof: a limit ordinal contains `∅, {∅}, {∅, {∅}}, …`, built
from the void by succession (`Limit.numeral_mem`).

## 23. Sites, history and the event (Meditations 16–18, `Site.lean`)

### 23.1 What Badiou says

"I will term evental site an entirely abnormal multiple; that is, a multiple
such that none of its elements are presented in the situation" (p. 175).
"I will term situations in which at least one evental site occurs
historical" (p. 177), and "in a natural situation there is no such site"
(p. 177). A site is relative: "A multiple is a site solely in situ"
(p. 176).

In Meditation 18, the ontological schema of a site in `α` is an element `β`
with `α ∩ β = ∅`, and the axiom of foundation "poses that in fact every pure
multiple is historical, or contains at least one site" (p. 185). This
raises a puzzle: if every multiple is historical, what becomes of natural
multiples? Badiou's answer is that "the void alone founds an ordinal; more
generally, it alone founds a transitive set (this is an easy exercise tied
to the definition of transitivity)" (p. 188), and he redefines the
historical: a set formalizes a historical situation when it has a founding
element that is not the name of the void (p. 189). On the same page he
characterizes nature: "a pure multiple is natural (is an ordinal) if it is
founded by the void alone, and if everything which belongs to it is equally
founded by the void alone" (p. 189).

The matheme of the event is `e_X = {x ∈ X, e_X}` (p. 179): an event presents
the elements of its site and itself. Ontology forbids it, because
self-belonging contradicts foundation.

### 23.2 What the formalization confirms

Sites, history and foundation are defined as Badiou defines them
(`IsSite`, `Historical`, `Founding`, `exists_founding`). Natural situations
present no site (`not_historical_of_natural`). Every non-empty multiple is
historical or presents the void (`historical_or_void_mem`), which is exactly
what foundation yields once void sites are excluded. Sites are relative:
any non-empty `X` is a site in `{X}` but not in `X ∪ {X}`
(`isSite_singleton`, `not_isSite_succ`), and `{{∅}}` is historical
(`historical_example`). Badiou's "easy exercise" is proved
(`foundedByVoidAlone_of_isTransitive`), and ordinals are founded by the void
at every depth (`Natural.hereditarily_foundedByVoidAlone`). Finally, no
multiple is an event at any site (`isEventAt_iff`, `no_event`).

### 23.3 What fails, and why

**Finding 35: the definition of a site does not exclude the void, and
Badiou repairs it later.** Read literally, the definition on p. 175 makes
`∅` a site of every situation that presents it, vacuously: `∅` has no
elements, so none of them is presented. Every non-zero ordinal would then be
historical, contradicting "in a natural situation there is no such site"
(p. 177). Badiou notices this three meditations later and repairs it on
p. 189 by requiring a non-void founding element. With that repair,
everything he says in these meditations is correct and is proved above.

**Finding 36: "founded by the void alone" does not characterize nature.**
The characterization of p. 189 holds in one direction
(`Natural.hereditarily_foundedByVoidAlone`) but not the other. The
counterexample is the two-element set `{∅, 2}`, that is,
`{∅, {∅, {∅}}}` (`voidFoundedNonNatural_spec`). Its only founding element is
`∅`, and the same holds for each of its elements (`∅` and the ordinal `2`)
and for everything below them. But it is not an ordinal: it presents `2`
without presenting `1`, which belongs to `2`, so it is not transitive, not
even normal. Void-foundation is a property of the *bottom* of a multiple,
while naturalness (normality) is a property of every level. A multiple can
be founded by the void alone at every depth and still contain singular
terms. The equation "nature = void-founded" is false; Badiou's own
definition in Meditation 12, "normal at every level", is the right one.

### 23.4 What it means

The ontological prohibition of the event, which is the formal heart of
Part IV of *Being and Event*, is correct: foundation rules out every
multiple of the form `e = X ∪ {e}`. The two findings concern the
description of nature, not the event. Finding 36 matters because Badiou
uses void-foundation to say what is *stable* about nature, as opposed to
history. The counterexample shows that being founded by the void says
nothing about the internal coherence of a multiple, which is what normality
expresses. In his own vocabulary, a multiple can be historically inert
(every site in it is void) without being natural.

## 24. The errancy of the excess (Meditation 26, `Excess.lean`)

**What Badiou says.** Cantor's theorem gives "the absolute quantitative
excess of the state over the situation", and König's theorem constrains it.
Easton's theorem then shows how little else is decided (pp. 279–280):
"given a cardinal λ, which is either ω₀ or a successor cardinal, it is
coherent with the Ideas of the multiple to choose, as the value of |p(λ)| …
any cardinal π, provided that it is superior to λ and that it is a
successor cardinal". For `p(ω₀)` one may posit, he says, any cardinal "as
immense as you like, provided that it is a successor". Hence "the
quasi-total errancy of the excess of the state over the situation".

**What the formalization confirms.** The three constraints that set theory
proves are formalized: `κ < 2^κ` (`easton_cantor`), monotonicity
(`easton_monotone`), and König's `κ < cf(2^κ)` for infinite `κ`
(`easton_koenig`). In particular `2^ℵ₀ ≠ ℵ_ω`
(`continuum_ne_aleph_omega`): the errancy is not total.

**Finding 37: Badiou understates Easton.** Easton's theorem says that for
regular `κ` (which includes `ω₀` and all successors), the *only* constraints
on `2^κ` are monotonicity and König's condition `cf(2^κ) > κ`. A successor
cardinal always meets König's condition (`koenig_of_succ`), so Badiou's
"successor" clause is sufficient but not necessary. Limit cardinals of large
enough cofinality are also allowed. The cleanest example is `ℵ_(ω₁)`: it is
not a successor (`aleph_omega_one_not_succ`), yet it exceeds `ℵ₀` and its
cofinality `ℵ₁` exceeds `ℵ₀` (`aleph_omega_one_meets_koenig`). By Easton,
`2^ℵ₀ = ℵ_(ω₁)` is consistent with set theory, and Badiou's paraphrase
excludes it. (The consistency itself needs forcing over models of set
theory and is not formalized; what is formalized is that `ℵ_(ω₁)` passes
every constraint set theory proves.)

**What it means.** The "un-measure" of the state is *larger* than Badiou
says, which strengthens his thesis rather than weakening it. And the one law
that survives is sharper than his paraphrase: not "be a successor" but
"have cofinality above `λ`". That is a law about how a cardinal is
approached from below, a structural constraint rather than a constraint of
size. It is the same kind of fact that decided Finding 7 in Section 9.3,
where `ℶ_ω`, approached by a countable sequence, could be outrun by a world
built from countably many levels.

### 24.1 Meditations 27–29: the constructible universe (Findings 54–55)

*Lean:* `BeingAndEvent/Constructible.lean`, `ConstructibleReals.lean`, on the
vendored constructible library `ZFCForcing/Constructible/` (Gödel's inner
model theorem, `V = L` in `L`, `L ⊨ CH`; Chucheng Xiang's work, credited in
Section 26 and Appendix B).

**What Badiou says.** Meditation 27 names three orientations of thought about
the excess of the state, and ties each to a doctrine: "To the first
orientation corresponds the doctrine of constructible sets, created by Godel
and refined by Jensen. To the second orientation corresponds the doctrine of
generic sets, created by Cohen. The correspondence for the third is the
doctrine of large cardinals" (p. 284). Meditation 28 is the philosophical
portrait of the first, nominalism: "there is no place for an event to take
place" (p. 289). Meditation 29 (pp. 295–314) is the mathematics. For a set
`a`, `D(a)` is the set of parts of `a` definable by an explicit formula
"whose field of application, parameters, and quantifiers are solely referred
to a itself" (p. 297), so that "'there exists' is understood as 'there exists
in a'" (p. 297). Then `L₀ = ∅`, `L_{S(α)} = D(L_α)`, unions at limits
(p. 298), and a set is constructible if it belongs to some level. Badiou
argues that the hypothesis that every set is constructible is irrefutable
(p. 300), that it makes foundation and choice theorems (pp. 304–306), that it
gives the generalized continuum hypothesis (pp. 307–309), and that large
cardinals show how narrow `L` is (pp. 309–314). Appendix 4 (pp. 453–455)
proves that every ordinal is constructible.

**What checks out.** Almost all of it, and much of it by the vendored library,
which proves all of ZFC in `L` and not only Badiou's seven axioms. The claim
that the hypothesis is irrefutable is a theorem: if ZFC has a model, so does
ZFC together with "every set is constructible" (`VeqL_consistent`), by the
relativization argument Badiou gives on p. 300. His exercise on p. 299, that
a constructible set first appears at a successor level, as a definable part
of the level before, is proved (`birthL_succ`). Foundation from the levels
(pp. 304–305) is his argument, formalized as written: if `y ∈ x` and `x` is
constructible then `y` is born strictly earlier (`birthL_mem_lt`,
`InL_not_mem_self`, `wellFounded_L_of_ordinals`). Union and "ordinal" are
absolute for `L`, `val_sUnionM` being Badiou's own example (pp. 302–303), and
every cardinal of the universe is a cardinal of `L`
(`isCardinalM_L_of_isCardinalM`), the direction of p. 307 that is a theorem;
the converse is, as he says, possible and never provable in ZFC. The global
well-order and choice in `L` (`LModel_models_axChoice`) and `L ⊨ CH`
(`LModel_models_CH`, for `α = 0`) are confirmed; the generalized hypothesis,
Scott's and Rowbottom's theorems and the large cardinal definitions rest on
the literature and are not formalized. Meditation 28's two small pieces of
mathematics (ordinals as "transitive intrications", p. 286; the pure
ultra-one indistinguishable from its singleton, pp. 289–290) are
extensionality and are right.

**Finding 54: "the classic sets of active mathematics … are all
constructible" (p. 303) is not a theorem.** Badiou writes: "no mathematician
could ever exhibit a non-constructible multiple. The classic sets of active
mathematics (whole numbers, real and complex numbers, functional spaces,
etc.) are all constructible" (p. 303). For the whole numbers this is true
(`InL_of_ord`). For the real numbers it is false as a statement about ZFC, and
much stronger than the continuum hypothesis: if every real of a model `N` of
ZFC is constructible in `N`, then `N ⊨ CH` (`CH_of_reals_constructible`;
likewise `CH_of_powerset_omega_constructible` for the set of reals). The proof
is Gödel's argument relativized: `L ⊨ CH` gives a bijection between the reals
of `L` and `ω₁^L`, it is still a bijection in `N`, the reals of `L` are those
of `N` by hypothesis, and `ω₁^L ⊆ ω₁^N`. And in the Cohen extension `S(♀)` of
Meditation 36, which satisfies `¬CH`, there is a non-constructible real and
the set of reals is not constructible
(`cohen_extension_has_nonconstructible_real`,
`cohen_extension_powerset_not_constructible`). The remark thus contains, on
p. 303 and as an observation, the result he derives on pp. 307–309 as a
consequence: that the state of `ω₀` is as small as possible. If
constructibility of the reals were an empirical given, so would be CH. What is
true is what he says on p. 310: "Without the possibility of exhibiting at least
one non-constructible set one cannot know to what degree constructivist thought
deprives us of multiples". For the continuum the loss is calculable once the
model is given: in the Cohen extension `L` thinks the continuum is `ω₁` while it
is at least `ω₂`.

The nominalist reason for irrefutability fails in the same way. Badiou says:
"The nominalist is always justified in saying that this counter-example,
because it has been isolated and described, is in fact an example" (p. 289),
and "if you demonstrate that such a set is not constructible, it is because you
were able to construct it" (pp. 299–300). This looks like a principle:
whatever the language can pick out is constructible. It is not. The definition
that builds the hierarchy is *immanent*: its quantifiers range over the level
alone. But set theory also defines sets by formulas whose quantifiers range
over everything, and "the set of all subsets of `ω`" is one, with no
parameters; in the Cohen extension it is defined and not constructible. What
is true is the weaker statement that ZFC cannot *prove* of any defined set that
it is not constructible, because `V = L` is consistent. The reason is
relativization, not that definition is construction. Badiou says what escapes
it: the aporia of the indiscernible "can be circumvented … such is the entire
point of the thought of the generic" (p. 300). The Lean theorem is such a
circumvention for the reals: not exhibited, but guaranteed by `¬CH`.

**Finding 55: four slips of exposition in Meditation 29, and one unstated
axiom in Appendix 4.** None changes a conclusion.

1. *p. 298.* "There is only one such part: {∅}" for the definable parts of
   `∅`. The only definable part of `∅` is `∅`; `{∅}` is the set `D(∅)` of
   definable parts (`defPow_empty`, `L_one`). Appendix 4 (p. 453) has it right.
2. *p. 308, first.* "`|L_{S(ω_α)}| = ω_{S(α)}`" where `L_{ω_{S(α)}}` is meant.
   For infinite `β`, `|L_β| = |β|`, so `|L_{S(ω_α)}| = ω_α`. The previous
   sentence has the right index.
3. *p. 308, second.* "`|pᴸ(ω_α)| < ω_{S(α)}`" where `≤` is needed. As
   printed it contradicts Cantor's theorem together with the fact that no
   cardinal lies between `ω_α` and its successor
   (`not_cardLt_between`, `not_cardLt_powerset_succCardM`). The text says "at
   the most equal" just before, so `≤` is the intent.
4. *p. 311.* The first inaccessible is said to be "the πth inaccessible
   cardinal". The first inaccessible has no inaccessible below it. The
   property, `π` inaccessibles below `π`, belongs to a Mahlo cardinal, which
   is the thing being introduced. A garbled sentence, perhaps in translation.
5. *Appendix 4.* The proof that every ordinal is constructible takes "the
   level `L_γ` as the maximum of the levels to which the elements of α
   belong". That needs the image of `α` under "first level containing `β`" to
   be a set, that is, Replacement, which is not said. The library proves
   `α ⊆ L_α` by induction instead (`InL_of_ord`).

**What it means.** The first orientation of Meditation 27 gives the minimal
state: with constructibility, the excess of the state is normalized, "the
state succeeds the situation" (p. 309). Findings 54 and 53 together show the
price. Constructibility is not an empirical feature of mathematical practice
but a decision about the real line, which Cohen's extension reverses without
any large cardinal; and the argument that the nameable is all there is does
not survive the difference between defining inside a level and defining over
the universe. Foundation as a theorem (pp. 304–305) changes the status of the
exclusion of the event, from decided to deduced, but not its content: the
generic extension also satisfies foundation. In the paper's terms, Badiou's
three orientations are three answers to one question, and what Lean adds is
that the first answer is consistent, and also that it is a *choice*, not a
description of what mathematicians meet.

**Not done.** GCH in `L` for every `ω_α` (the library has `α = 0`); the
absoluteness of the level function; Gödel's relative consistency of choice from
ZF (the library takes choice in the ambient model); an explicit non-constructible
real in `S(♀)` (the Cohen real itself); Scott, Rowbottom and the large
cardinals, which are literature.

## 25. Conditions, the generic and its names (Meditations 33–34)

### 25.1 What Badiou says

A set of conditions `©` carries an order: "If π₁ ⊂ π₂, we will say that the
condition π₂ dominates the condition π₁" (p. 364). Principle (d): "Every
condition is dominated by two conditions which are incompatible between
themselves" (p. 365). A *correct* part obeys two rules: it is closed under
dominated conditions (Rd1), and any two of its conditions are dominated by a
third in it (Rd2). "Let's term domination a set of conditions such that any
condition outside the domination is dominated by at least one condition
inside the domination" (p. 368). A correct part is *generic* for a
situation `S` when it meets every domination that belongs to `S` (p. 370).

Meditation 34 then argues two things. Inside `S`, "no generic part exists"
(p. 372), because the exterior of any correct part of `S` is a domination
that the part misses. But for the ontologist outside `S`, if `S` is
denumerable, a generic part exists, constructed by a recurrence along the
list of dominations (pp. 373–374): "It is a law of being that in every
denumerable situation the state counts as one a part indiscernible within
that situation" (p. 375). Finally, the generic part is named. "A name is a
multiple whose elements are pairs of names and conditions" (p. 376). Its
referent is the set of referents of the names paired with a condition in
the generic part (p. 380). Canonical names refer to the same multiple
whatever the generic part, so `S` is included in its extension (p. 382),
and one name refers to the generic part itself: "a name for the
indiscernible, a name, however, which does not discern it" (p. 383).

### 25.2 What the formalization confirms

`Generic.lean` works for any preorder of conditions.

- Badiou's dominations are exactly the dense (cofinal) sets of forcing
  (`isDomination_iff_isCofinal`). The vocabulary of Meditation 33 is the
  standard vocabulary of forcing, renamed.
- Under principle (d), the exterior of a correct part is a domination
  (`IsCorrect.compl_isDomination`, pp. 367–368, 372). Hence if the situation
  contains the exterior of each of its parts, no generic part belongs to it
  (`IsGeneric.notMem`); in Badiou's vocabulary of properties, a generic part
  is not discernible (`IsGeneric.not_discernible`). With every part of `©`
  available, there is no generic part at all (`no_absolute_generic`): "it
  seems that God alone can be indiscernible" (p. 372).
- For a denumerable situation, a generic part through any given condition
  exists (`exists_generic`). Badiou's recurrence is Mathlib's
  `Order.sequenceOfCofinals`, the Rasiowa–Sikorski lemma. Both halves
  together give `exists_indiscernible`.

`Series.lean` checks Badiou's running example, finite series of 0s and 1s.
Principle (d) holds (`choicePrinciple`). "End in a 1" and "have at least `n`
1's" are dominations (`endsInOne_isDomination`, `atLeastOnes_isDomination`),
"but not, note, with 'begin by a 1', which does not discern a
domination-see for yourself" (p. 371): seen (`beginsWithOne_not_isDomination`).
"Only 1's" is a correct, discernible part whose exterior is a domination
(`onlyOnes_isCorrect`, `onlyOnes_compl_isDomination`). And a generic part
determines an infinite 0/1 sequence that differs from every sequence the
situation can discern (`realOf`, `exists_new_real`). That is Cohen's new
real, the concrete shape of Badiou's indiscernible.

`Names.lean` formalizes names as an inductive type (`Name`), whose built-in
well-foundedness is Badiou's stratification by nominal rank, with the
referent `ref` defined as on p. 380 (`mem_ref`). The name `{<∅, π>}` refers
to `{∅}` or to `∅` according as `π` is or is not in the generic part
(`rankZero`, p. 379). Canonical names refer to their multiple whatever the
generic part (`check`, `ref_check`). The canonical name of the generic part
refers to it (`genericName`, `mem_ref_genericName`), and one fixed name
refers to different multiples for different generic parts
(`ref_genericName_injective`). That is the precise sense of "a name which
does not discern it".

### 25.3 What fails, and why

**Finding 38: "∅ belongs to every correct set" is false for the empty
part.** Badiou writes: "A consequence of the rule is that ∅, the empty set,
belongs to every correct set" (p. 366). As Rd1 and Rd2 define it, the empty
part is correct (`isCorrect_empty`) and does not contain `∅`
(`not_bot_mem_empty`). The claim holds for non-empty correct parts
(`IsCorrect.bot_mem`), and generic parts are non-empty
(`IsGeneric.nonempty`), so nothing downstream breaks. Badiou needs
non-emptiness as a third rule, as in the standard definition of a filter.

A smaller slip in the existence proof: Rd2 is shown by forming `π₁ ∪ π₂` and
claiming it is a condition in the generic part (p. 374). For series this
union is the longer series, but in general a union of conditions need not
be a condition. The argument goes through by taking the later condition of
the recurrence itself as the common dominating condition, which is what
Mathlib's proof does.

### 25.4 What is not formalized

The restriction to names that belong to a denumerable transitive model `S`
is not formalized: without such a model inside Lean, the "extension" is the
whole universe, and the results above are statements about the calculus of
names. That calculus is exactly what Badiou's argument uses. The forcing
relation inside a countable model, the truth lemma and Cohen's theorem are
treated in the next two sections, on a model of set theory that does
contain the names.

## 26. Forcing and the subject (Meditations 35–36)

Meditations 33–34 build the generic part and its names. Meditations 35 and
36 are where the generic becomes a *subject*. Ontology, Badiou says, can
"help think the type of being to which the fundamental law of the subject
corresponds, which is to say forcing" (p. 410). Checking these pages needs a
countable model of set theory inside Lean, a forcing relation defined over
it, and the theorem that the generic extension is again a model. That
machinery comes from a library we did not write.

**Credit.** The forcing core used here is Chucheng Xiang's
`zfc-forcing-lean` (Lean 4, Apache License 2.0), vendored into the
directory `ZFCForcing/` (its provenance, licence and the
few changes, mechanical ones and the parametrization of Cohen's theorem by
the cardinal `δ` (Section 27.7), are recorded in `ZFCForcing/README.md`). It provides
countable models of ZFC as first-order structures in Mathlib's model
theory, Kunen's forcing relation, the definability and truth lemmas, the
generic extension as a model of ZFC, the preservation of cardinals by chain
conditions, Cohen forcing with `¬CH` in the extension, and Gödel's
constructible universe with `CH`. **None of the mathematics in that
directory is ours.** What is ours is the Badiou layer in
`BeingAndEvent/Subject.lean`, `RankZero.lean`, `Extension.lean` and
`CohenConditions.lean`: the dictionary between his vocabulary and the
library's, the restatement of each of his claims in his words, the
counterexamples, and the combinatorics of his appendices, checked directly
on his own conditions.

The dictionary is short. Badiou's quasi-complete denumerable situation `S`
is a countable model of ZFC; his conditions are a forcing poset, with "π₂
dominates π₁" as the forcing order; his minimal condition `∅` is the
poset's top element; the generic part `♀` is a generic filter; his names,
canonical names and generic extension `S(♀)` are the library's names,
check-names and forcing extension; and "π forces λ" is the library's
`Forces`. Two differences matter. The library does not require `S` to be
transitive or even well-founded, so Badiou's denumerable transitive model is
a special case and every confirmation below holds a fortiori in his
setting. And its forcing relation is Kunen's "weak" forcing, which is closed
under density: if densely many conditions below `π` force `λ`, so does `π`.
Badiou's own atomic clauses (Appendix 7) are not, which matters below.

### 26.1 The fundamental law of the subject

**What Badiou says.** Forcing must do two things: "if a condition π forces
a statement on the names, then, for any generic part ♀ such that π ∈ ♀, the
same statement, this time bearing on the referential value of the names, is
veridical in the generic extension S(♀)"; and "reciprocally, if a statement
is veridical in a generic extension S(♀), there exists a condition π such
that π ∈ ♀ and π forces the statement" (p. 412). He condenses them: "the
relation of forcing between π and the statement A applied to the names is
equivalent to the veracity of the statement A in any generic extension S(♀)
such that π ∈ ♀" (p. 412). And "since the relation 'π forces λ' is
verifiable in the situation S, we become masters of the possible veracity of
a formula in the extension S(♀) without 'exiting' from the fundamental
situation" (p. 412).

**Finding 41: the fundamental law of the subject is a theorem.** The two
bullet points together are the *truth lemma*: a formula is true in `S(♀)` of
the referents of some names exactly when some condition of `♀` forces it of
the names (`Subject.fundamental_law`). The condensed form is a different and
stronger statement, a *semantic characterization* of forcing: `π` forces `λ`
exactly when `λ` is true in every generic extension whose generic part
contains `π` (`Subject.forces_iff_forall_generic`). Its proof needs, below
every condition `q` that dominates `π`, a generic part through `q`, which
exists because `S` is denumerable, and then the density closure of forcing.
So the condensed form is true exactly in Badiou's setting, and the
denumerability of the situation does real work. "Verifiable in the
situation" is the *definability lemma*: for each formula, "π forces it of
these names" is defined by a formula inside `S` (`Subject.forces_definable`).
That is what makes forcing a resource of the inhabitant of `S`, Badiou's
figure for the subject.

The rest of the core of Meditation 36 is confirmed too. Badiou's clause for
negation, "π forces ¬(A) if no condition dominating π forces A" (p. 415),
is word for word the library's (`Subject.forces_not_iff`), with the
consistency requirement he derives it from
(`Subject.not_forces_not_of_forces`). "These axioms are all forced by ∅;
they are therefore veridical in any generic extension" (p. 416)
(`Subject.axioms_forced_by_one`), and the full theorem behind Appendix 8,
that `S(♀)` is a model of ZFC, is proved, including the power set and
replacement axioms whose verification Badiou leaves aside
(`Subject.generic_extension_models_ZFC`). If a statement is veridical in
`S(♀)`, it is consistent with set theory (p. 418;
`Subject.consistent_of_veridical`, `Subject.not_forces_and_forces_not`), and
"a veridical statement A in a generic extension S(♀) is either a theorem of
ontology or a statement undecidable by ontology" (p. 419;
`Subject.theorem_or_undecidable`, with "theorem" read semantically, as true
in every model, which Gödel's completeness theorem identifies with
provability). The continuum hypothesis is independent of ZFC
(`Subject.CH_independent`, `Subject.errancy_of_excess`), and Cohen's
conditions maintain cardinals (p. 426; `Subject.cohen_maintains_cardinals`).
Because Lean's type theory is stronger than ZFC, Lean proves ZFC consistent
outright, so the independence here is an outright theorem, not a relative
consistency result.

### 26.2 The three cases (Finding 42)

**What Badiou says.** For every formula there are "three possibilities"
(p. 414, repeated p. 416): a formula "forced by ∅, is veridical in any
extension S(♀)"; a formula "which is not forceable … is not veridical in any
extension S(♀)"; and a formula "forced by a condition π, is veridical in
certain extensions S(♀), those in which π ∈ ♀, and not in others" (p. 416),
"erroneous in others (when ¬(π₁ ∈ ♀))" (p. 414).

**What checks out.** The first two cases, with converses over a denumerable
situation: `∅` forces `λ` exactly when `λ` holds in every generic extension
(`Subject.forces_one_iff`), and `λ` is not forceable exactly when it holds in
none (`Subject.not_forceable_iff`).

**Finding 42: the third case is false as printed.** It says that if `π`
forces `λ`, then `λ` fails in the extensions whose generic part avoids `π`.
But forcing gives a sufficient condition for veracity, not a necessary one:
`λ` may be forced, in the same way, by other conditions incompatible with
`π`. Take three pairwise incompatible conditions `π₁, π₂, ρ`, which exist by
Badiou's principle d, and the statement "`π₁ ∈ ♀` or `π₂ ∈ ♀`". Then `π₁`
forces it; `∅` does not, since it fails in any extension through `ρ`, so it
falls under the third case; and yet it is veridical in every extension
through `π₂`, whose generic part does not contain `π₁`
(`Subject.printed_case_three_fails`). The same failure already occurs in
Badiou's own calculus with 0/1 series
(`Series.forced_true_without_forcing_condition`). The correct third case is
about extensions, not about a condition: a formula is forceable but not
forced by `∅` exactly when it is veridical in some generic extensions and
erroneous in others (`Subject.forceable_not_forced_iff`). That is the
"aleatory field" Badiou wants, and nothing in his argument depends on the
false clause. But the clause matters philosophically, because it makes a
truth's verdict hang on the presence of *one* term in the generic
procedure.

### 26.3 Deciding the undecidable (Finding 43)

**What Badiou says.** Meditation 35 gives three examples of what a subject
can know through forcing. The first: if certain terms force a statement and
others its negation, "this statement is undecidable in the situation",
because "it is not possible to modify the established veracity of a
statement by adding to a situation a truth of that situation; for that
would mean that in truth the statement was not veridical in the situation.
Truth is subtracted from knowledge, but it does not contradict it"
(p. 406). Three outcomes follow: the statement "will have been veridical",
"will have been erroneous", or "it will have remained undecidable", if
"nothing forces it in the truth which results from such a procedure"
(p. 407).

**Finding 43: a truth can change what is veridical in the situation, and it
always decides.** The sentence "it is not possible to modify the
established veracity of a statement" has two readings, and they come
apart. If "veridical" means *proved by ontology*, it is true: theorems hold
in every generic extension, and a statement that some condition forces and
another refutes is consistent both ways
(`Subject.undecidable_of_forced_both`). But if "veridical" means *true in
the situation*, which is how Badiou uses the word everywhere else, it is
false. There is a denumerable quasi-complete situation in which the
continuum hypothesis is veridical, the constructible universe of a
countable model, and a generic extension of it in which CH is erroneous
(`Subject.veracity_modified`). Badiou himself needs the second reading to be
false: two pages later "quantitative evaluations and hierarchies may be
upset in the new situation" (p. 408), and Meditation 36 shows a cardinal of
`S` absented in `S(♀)` (p. 424), so "δ is a cardinal" is veridical in `S`
and erroneous in `S(♀)`. The conclusion should be "undecidable *by
ontology*", not "undecidable *in the situation*": the situation itself
decides every sentence.

The third outcome cannot happen at all. In every generic extension some
condition of `♀` forces the statement or forces its negation
(`Subject.generic_decides`), because the conditions that decide a statement
form a domination (`Subject.decide_dense`), and a generic part meets every
domination of the situation. "Undecidable" can describe a finite stage of
the procedure, when the enquiries made so far contain no deciding term. It
cannot describe the truth that results.

The other two examples check out. "All the multiples of the fundamental
situation are also presented in the new situation. They cannot disappear"
(p. 407): the canonical names embed `S` into `S(♀)` injectively, preserving
and reflecting belonging (`Subject.nothing_disappears`). And the *principle
of inexistents*, "If a presentation's qualification in the new situation is
linked to an inexistence, then this presentation was already qualified thus
in the ancient situation" (p. 409), is a downward absoluteness, confirmed for
its central instance: a multiple of `S` that is a cardinal in `S(♀)` was a
cardinal in `S` (`Subject.principle_of_inexistents`). It is one-way, as
Badiou says, and the failure of the converse is exactly the absenting of
cardinals.

### 26.4 Negation (Finding 47)

Badiou gives the negation clause a philosophical reading: "it is possible to
deny once one is not constrained to affirm. This modality of the negative is
characteristic of subjective or post-evental negation" (p. 415).

**Finding 47: for density-closed forcing, negation is not modal.** With
Kunen's forcing, a condition forces `¬¬A` exactly when it forces `A`
(`Subject.forces_not_not_iff`). The generic extension is a classical model,
and its forcing relation inherits classical logic. Badiou's modal reading is
accurate for the other standard presentation, "strong" forcing, whose atomic
clauses are not closed under density; there `¬¬A` is forced wherever `A` is
forced densely, which is weaker than forcing `A`. His own Appendix 7
relation is of that strong kind (Section 27.1). So the "modality of the
negative" belongs to one presentation of forcing, not to forcing as such, and
at the level of truth in `S(♀)` there is no modal residue. This sets off the
two volumes sharply. The subject of *Being and Event* decides within a
classical universe. The non-classical negation of *Logics of Worlds*, the
Heyting reverse (Sections 4 and 11.5), is a genuinely new element of the
later book, not something already present in forcing.

**Forcing in the Greater Logic.** The transcendental of Book II and the forcing
relation of this section are one structure: with the lower sets of a poset of
conditions as the transcendental, dependence is forcing implication, names form
an object with no inexistent, and a generic filter is a point (Section 15.5,
Findings 56–60). On that reading Book I's political trace `ε ⇒ {St (A) = α}`
is a forcing statement, and its claim that the event fixes the measure is
imprecise (Finding 57).

## 27. The appendices on forcing (Appendices 7–12)

### 27.1 Appendix 7: forcing equality for names of rank 0 (Finding 44)

Appendix 7 is Badiou's one worked calculation of a forcing relation. A name
of nominal rank 0 is a set of pairs `⟨∅, π⟩`, so it is determined by the set
`App(μ)` of its conditions, and it refers to `{∅}` if one of them is in `♀`
and to `∅` otherwise. Badiou defines `Inc(μ₁)`, the conditions incompatible
with every condition of `μ₁`, poses that `π` forces `μ₁ = ∅` exactly when
`π ∈ Inc(μ₁)` (p. 463), introduces "reserves of domination" for inclusion
(p. 464), and recapitulates with a case split: if `Inc(μ₁)` is non-empty,
`π₃` forces `μ₁ ⊂ μ₂` exactly when `π₃ ∈ Inc(μ₁)`; if it is empty, exactly
when `App(μ₁)` and `App(μ₂)` are reserves of domination for `π₃` (p. 465).

**Finding 44: the recapitulated definition breaks the fundamental law, and
the proof uses a different one.** Forcing implies veracity for the printed
relation (`ref_eq_of_forcesEq`). The converse fails because of the case
split: when `Inc(μ)` is non-empty and `♀` contains a condition of `μ`, no
condition of `♀` forces `μ ⊂ μ`, although that inclusion is trivially
veridical (`Series.printed_converse_fails`). Badiou writes out the converse
only for one case, and there it is true (`converse_empty`), but his proof
passes through the broken clause. Its "key point" (p. 466) takes a
condition dominating a condition of `App(μ₁)` and says it forces
`μ₁ = {∅}` because both sets are reserves of domination for it, which is
wrong under the printed case split whenever `Inc(μ₁)` is non-empty
(`printed_proof_step_fails`). The proof is correct for the *disjunctive*
relation that drops the case split (`π ∈ Inc(μ₁)` **or** both reserves), and
for that relation the full equivalence holds
(`ref_eq_iff_exists_forcesEq`). So the repair is to read p. 465 as a
disjunction. Even repaired, the relation is not closed under density: the
minimal condition does not force `μ = μ`, though it is veridical in every
extension (`Series.bot_not_forces_self`). Badiou's relation is a strong
forcing, which is why his negation looks modal (Finding 47).

### 27.2 Appendix 8: the generic extension is quasi-complete

Badiou's four checks hold on the calculus of names: if `S` is denumerable so
is `S(♀)` (p. 467; `Name.countable_image_ref`); the referents form a
transitive set (`Name.isTransitive_image_ref`); and the union name of
p. 468 refers to the union, using both rules of correct parts as his sketch
says (`Name.ref_unionName`).

**Remark R8.** In the argument for separation, Badiou infers from
`R♀(μ₃) ∈ R♀(μ₁)` that "μ₃ ∈ Sna(μ₁)" (p. 470), that is, that `μ₃` is one of
the names figuring in `μ₁`. That does not follow, because names are not
determined by their referents (`Name.sna_slip`). What follows is that
`R♀(μ₃) = R♀(μ₅)` for some `μ₅` figuring in `μ₁` with a condition of `♀`
(`Name.exists_sna_of_mem_ref`), and the argument goes through with `μ₅`.
Separation in `S(♀)` is proved in full by the library.

### 27.3 Appendices 9 and 10: Cohen's parts and the collapse

Badiou's conditions for the errancy of excess are finite sets of triplets
`<α, n, x>` never containing both `<α, n, 0>` and `<α, n, 1>` (p. 420). They
are formalized exactly (`TCond`), with his incompatibility criterion
(`TCond.incompatible_iff`). The sets `D_γ` and `D_{γ₁γ₂}` of Appendix 9 are
dominations, obtained "by adding a fresh whole number", as he says, so every
part `γ(♀)` of `ω₀` is non-empty and distinct `γ` give distinct parts
(`TCond.part_nonempty`, `TCond.part_ne`, `TCond.exists_generic_parts`). With
the supplementary rule of p. 424, the two families of Appendix 10 are
dominations and a generic part defines "a function of ω₀ on δ"
(`CCond.exists_generic_onto`, `CCond.fRel_functional`). All confirmed.

**Remark R9.** On p. 420 Badiou glosses `<α, n, 0> ∈ ♀` as "α is paired with
n", while the definition of `γ(♀)` on p. 422 and Appendix 9 use the mark 1
for pairing.

### 27.4 Appendix 11: the antichain criterion (Finding 45)

Badiou's claim is that if a cardinal `δ > ω₀` of `S` is absented in
`S(♀)`, then `S` contains an antichain of conditions of cardinality greater
than `ω₀`. His proof takes a name of a function from a smaller ordinal `α`
onto `δ`, and the sets `©(βγ)` of conditions that force `f(β) = γ`. He shows
that for each `γ` some `©(βγ)` is non-empty, and that for one and the same
`β`, conditions of `©(βγ₁)` and `©(βγ₂)` are incompatible when `γ₁ ≠ γ₂`
(p. 475; `Subject.same_argument_incompatible`). Then he concludes that "we
have constructed in S … sets of conditions ©(βγ) such that none of them are
empty, and each of them solely contains conditions which are incompatible
with the conditions contained by each of the others" (p. 476).

**Finding 45: the construction of Appendix 11 is wrong, and the conclusion
is right.** Not all `©(βγ)` are non-empty, only one per `γ`, and conditions
in `©(β₁γ₁)` and `©(β₂γ₂)` with `β₁ ≠ β₂` can be compatible. It happens in the
very collapse of Appendix 10, where `δ` is absented: `{<0, γ₁, 1>}` forces
`f(0) = γ₁`, `{<1, γ₂, 1>}` forces `f(1) = γ₂`, and the two are compatible
(`CCond.appendix11_gap`). The conclusion survives by counting. Group the
`γ` by a chosen `β`; within a group, one condition per `γ` gives an
antichain. If every antichain has at most `κ` elements, then
`|δ| ≤ |α| · κ` (`card_le_mul_of_cover`), which is impossible for `κ = ω₀`
and `|α| < |δ|` (`not_cover_of_countable_antichains`). So denumerable
antichains do maintain the cardinals (`Subject.maintained_of_antichains`).

### 27.5 Appendix 12: every antichain is denumerable (Finding 46)

**Finding 46: Appendix 12 is a correct, non-standard proof, with a slip in
its example.** Badiou's proof that Cohen's conditions have no uncountable
antichain is not the textbook one, which uses the Δ-system lemma (as the
library does). He partitions an antichain by the length of its conditions,
fixes a condition of length `p + 1`, sorts the others by which of its
triplets they contradict, observes that the conditions in one piece share a
triplet and "cannot be so [incompatible] due to their common element",
removes it, and descends to length `p` (p. 478). This is a correct proof, and
it is formalized as written, in direct rather than contradiction form, for
any set of keys (`TCond.antichain_countable`). His example of an infinite
antichain, `π_n = {γ̄₀, …, γ̄_{n−1}, γ_n}` "where γ_n is an indeterminate
triplet compatible with γ̄₀, …, γ̄_{n−1}" (p. 479), needs more than
compatibility: `γ₁ = γ̄₀` is compatible with `γ̄₀`, and then `π₂` would contain
both `γ̄₀` and its contrary (`TCond.printed_antichain_slip`). With fresh
triplets the construction works (`TCond.exists_infinite_antichain`).

### 27.6 The extension adds no ordinal (Finding 52)

**What Badiou says.** At the opening of the exploration of the generic
extension, Badiou announces: "the extension S(♀) does not contain any
supplementary ordinal with respect to S" (p. 384), meaning "the *natural*
part of a generic extension remains that of the fundamental situation:
extension via the indiscernible leaves the natural multiples invariant"
(p. 384). The reason this concerns nature is Section 21: the natural
multiples are exactly the ordinals. The claim is repeated in the summary of
Meditation 36 (p. 428, item j), and it is load-bearing in Appendix 11: to
show that an absented cardinal needs an uncountable antichain, Badiou takes a
function from an ordinal `α` onto `δ` in `S(♀)` and says "we know that the
ordinals of S(♀) are the same as those of S (Meditation 34, Section 6).
Therefore the ordinal α is an ordinal in S" (p. 475). Without it `α` would
have no canonical name in `S` and the argument would not start.

His proof (p. 385) takes the least ordinal `α` that belongs to `S(♀)` and not
to `S`. Every `β ∈ α` is in `S` and has a canonical name `μ(β)`, so
`μ = {⟨μ(β), ∅⟩ / β ∈ α}` has value `α`, and by recurrence its nominal rank is
at least `α`. Ranks of names in `S` are ordinals of `S`, and `α ∉ S`, so "the
name μ does not belong to S, and thus the ordinal α is not named in S" and
cannot belong to `S(♀)`, "because 'belonging to S(♀)' means precisely 'being
the referential value of a name which is in S'" (p. 385).

**Finding 52: the claim is true, and the proof on p. 385 is incomplete.**
The supposition "`α` belongs to `S(♀)`" gives *some* name `ν ∈ S` with value
`α`; it does not say that `ν` is the canonical `μ`. What Badiou shows is
that `μ ∉ S`, which rules out one candidate. The contradiction needs that
*every* name whose value is `α` has nominal rank at least `α`, the general
fact that the rank of the value of a name is bounded by the rank of the
name; the proof on p. 385 only proves its instance for canonical names. The
missing lemma is `Subject.ordinal_subset_nameRank`: if some condition forces
`σ = β̌`, the canonical name of an ordinal `β` of `S`, then `β` is contained
in the nominal rank of `σ`. The proof is by induction on `β`: for `γ ∈ β` the
pair `⟨γ̌, ∅⟩` is in `β̌`, so forcing `σ = β̌` supplies a pair `⟨σ', s⟩ ∈ σ`
with a condition forcing `σ' = γ̌`, and induction applies to `σ'`, whose rank
is below that of `σ`.

From it, `Subject.ordinals_exactly` says that an element of `S(♀)` is an
ordinal of `S(♀)` if and only if it is the image `β̌` of an ordinal `β` of `S`
(`Subject.exists_ordinal_embed` for the hard direction,
`Subject.ordinals_persist` for the easy one). Write `x = R♀(τ)` with `θ` the
nominal rank of `τ`. The ordinal `θ + 1` of `S` is neither the value of `τ`
(that would give `θ + 1 ⊆ θ`) nor the value of any name occurring in `τ`
(that would give `θ + 1 ⊆ rank π ∈ θ`), so by trichotomy `x` lies below
`θ + 1` and is some `β̌`. The lemma is used for all names, and minimality of
`α` is not needed. The statement holds for any model of ZFC, not only a
countable transitive one (`BeingAndEvent/Ordinals.lean`, on the vendored
library). For a countable transitive `S` it says literally that `S` and
`S(♀)` have the same ordinals.

**What it means.** Nature is rigid while quantity is errant. A cardinal of
`S` can be absented in `S(♀)`, no longer a cardinal (p. 475), but it remains
an ordinal, and no new ordinal ever appears. What changes is the *state*:
which parts of `ω₀` exist, how many, which ordinals count as cardinals. This
is the precise form of Badiou's remark that the extension "is neither more
complex nor more natural than the situation" (p. 386). It does not touch
"Nature does not exist": the ordinals of `S(♀)` still form no set.

### 27.7 Cohen's theorem for every cardinal (Finding 53)

**What Badiou says.** The aim of Meditation 36 is the errancy of excess: the
cardinal of `p(ω₀)` has no fixed value. In his order of choices: "We shall
show that |p(ω₀)| can, in a generic extension S(♀), surpass an absolutely
indeterminate cardinal δ given in advance" (p. 420), with `δ` "an
indeterminate cardinal of S, such that it is superior to ω₀ (in S)" (p. 420).
First a cardinal of the situation, then an extension. The construction
(Section 27.3) gives, for each `γ ∈ δ`, a part `γ(♀)` of `ω₀`, pairwise
different, so `|p(ω₀)|` is "at least equal to δ" (p. 422). The worry is
whether `δ` is still a cardinal in the extension: "Is it certain that δ is
still a cardinal in the generic extension?" (p. 423). Cohen's conditions
have only denumerable antichains (Appendix 12), so "the cardinals are all
maintained" (p. 426), with the moral that "A generic procedure can reveal the
errancy of quantity, but it cannot cancel out the being in respect of which
there is quantitative evaluation" (p. 426). The summary repeats the result:
"sets of conditions exist which force, in a generic extension, the set of
parts of ω₀ to surpass any given cardinal of that extension" (p. 428,
item k).

**What the formalization shows.** The vendored library proved Cohen's theorem
for one cardinal, `δ = ω₂`. Nothing in its proof uses more than "`δ` is a
cardinal above `ω₁`", so the Cohen file is now stated for an arbitrary
`δ`: `cohenPosetAt δ` is the poset of finite partial functions
`δ × ω ⇀ 2`, `cohenPosetAt_ccc δ` its countable chain condition, and
`cohenAt_models_not_CH` says that for a cardinal `δ` of `S` with `ω₁ ∈ δ` and
any generic part, the image of `δ` is a cardinal of `S(♀)`, injects into the
set of parts of `ω₀` there, and `S(♀) ⊨ ¬CH`. The mathematics is Chucheng
Xiang's; the parametrization is the only change to his file
(`ZFCForcing/README.md`). Badiou's statements, in `Subject.lean`:

| Badiou | Lean |
|---|---|
| For every cardinal `δ` of a denumerable `S` with `ω₁ ∈ δ`, an extension where `δ` stays a cardinal, `|δ| ≤ |p(ω₀)|` and CH fails (p. 420) | `errancy_of_excess_any` |
| "The cardinals are all maintained" (p. 426), for conditions over any `δ` | `cohenAt_maintains_cardinals` |
| Every cardinal of `S(♀)` is the image of a cardinal of `S` (the converse of the principle of inexistents, p. 426) | `cardinals_of_extension` |
| Strict version: for every cardinal `δ ≥ ω₁` an extension with `|δ| < |p(ω₀)|` (conditions over `δ⁺`) | `errancy_of_excess_surpass` |
| In every situation some cardinal has no injection into the set of parts of `ω₀` | `no_extension_surpasses_every_cardinal`, `exists_cardinal_not_le_parts` |

The converse in the third row needs Finding 52: an element of `S(♀)` that is
an ordinal is already an image, so nothing but images of cardinals of `S` can
be a cardinal of `S(♀)`. Countability of `S` is used only to obtain the
generic part, as in Badiou's remark that "if the situation is denumerable,
there exists a generic part" (p. 427, item d).

**What checks out.** Badiou's claim is true in the order of Section 4: for
every cardinal given in advance there is an extension where the state is at
least that large, the cardinal survives, and CH is false. The excess of the
state has no bound that the situation can name. Together with Finding 52,
Cohen's extension changes neither the natural multiples nor the list of
cardinals; what changes is where the state sits in that list. This is the
sense of the sentence of p. 426: the being of quantity is untouched, and its
evaluation is errant.

**What fails: two slips (Finding 53).**

- *The summary reverses its quantifiers.* "To surpass any given cardinal of
  that extension" (p. 428, item k), read in the order written (one extension,
  then all its cardinals), says that one set of conditions makes `p(ω₀)`
  exceed every cardinal of the extension. That is false in every
  situation: `p(ω₀)` is a set with a cardinality `c`, and `c⁺` is a cardinal
  of the extension it does not reach (`no_extension_surpasses_every_cardinal`).
  Section 4's "given in advance" (p. 420) is the correct order. The point
  survives, sharper: in each extension the state *has* a definite measure;
  what errs is that no measure is fixed by `S`.
- *A strict sign where the construction gives a weak one.* On p. 424 Badiou
  writes "the conclusion |p(ω₀)| > |δ| possesses the full sense of the
  veridical errancy of statist excess", while pp. 422, 423, 425 and
  Appendix 9 prove `≥`. Strictness follows by applying the construction to the
  next cardinal, which is also maintained (`errancy_of_excess_surpass`).

What is proved is a lower bound, not a value, and Badiou rightly claims no
more here: the continuum cannot have countable cofinality (König), so it can
never be `ℵ_ω`. The place where he is loose about this is his statement of
Easton's theorem (Finding 37), not Meditation 36.

### 27.8 What it means

**The ontological schema of the subject stands.** Badiou's claim that
ontology can think "the type of being to which the fundamental law of the
subject corresponds" (p. 410) rests on the fundamental law, the
definability of forcing, the quasi-completeness of `S(♀)` and the
independence of CH. All of these are theorems, in his formulations, over a
model more general than his (Finding 41).

**The verdict of a truth is not tied to one term.** The third case
(Finding 42) and the "undecidable" outcome (Finding 43) both make a
statement's fate in `S(♀)` depend on whether one particular condition
belongs to the generic part. Mathematically, the fate of a statement
depends on which of the conditions deciding it the generic part meets, and
it always meets one, because they form a domination. A generic truth is
complete. This sharpens Badiou's own definition of the subject as that
which decides an undecidable from the standpoint of an indiscernible
(p. 407): the decision is guaranteed, and it can be reached through many
mutually incompatible terms.

**A truth can change what is true in the situation; it cannot change what
ontology proves.** Badiou's own doctrine of disqualification (p. 408) and
the absenting of cardinals (p. 424) require that truths change veracity in
the situation. The principle of inexistents (p. 409) is the correct limit
on that power: a truth can make a positive statement true or falsify a
qualification, but it can never make a non-existence appear that was not
already there.

**The extension changes the state, not nature or the cardinals.** No new
ordinal appears (Finding 52, whose proof Badiou leaves incomplete), the
cardinals of `S(♀)` are exactly the images of those of `S` from `ω₁` on, and
Cohen's theorem holds for every cardinal given in advance (Finding 53).
Quantity errs in where the state sits among the cardinals, not in which
cardinals there are.

**The appendices are mostly sound, with local slips.** Appendices 8, 9, 10
and 12 check out, and Appendix 12's induction on length is an elegant
correct proof. Appendix 7's recapitulated definition and Appendix 11's
construction need repairs, and both repairs are small.

## 28. Summary and implications for the two volumes

| # | Claim | Page | Status | Lean |
|---|---|---|---|---|
| 35 | Sites exclude the void; nature has no sites | 175, 177, 189 | Definitional gap, repaired by Badiou on p. 189 | `IsSite`, `not_historical_of_natural` |
| 36 | Natural = founded by the void alone, hereditarily | 189 | **False**: `{∅, 2}` | `voidFoundedNonNatural_spec` |
| 37 | Easton: any *successor* above `λ` is a possible `|p(λ)|` | 279–280 | **Understated**: the constraint is König's cofinality condition; `ℵ_(ω₁)` is allowed | `aleph_omega_one_meets_koenig` |
| 38 | `∅` belongs to every correct set | 366 | **False** for the empty correct part; true for generic parts | `isCorrect_empty`, `IsCorrect.bot_mem` |
| 39 | The point of excess | 84–85 | Observation: it does not use foundation, so the excess of the state is independent of the prohibition of the event | `point_of_excess`, `russellPart_eq_self` |
| 41 | The fundamental law of the subject: forcing ↔ veracity; definability; consistency; CH independent | 410–419, 426 | **Confirmed**, in both of Badiou's forms | `Subject.fundamental_law`, `Subject.forces_iff_forall_generic`, `Subject.CH_independent` |
| 42 | Third case: forced by `π`, so erroneous where `π ∉ ♀` | 414, 416 | **False**; correct form is about extensions | `Subject.printed_case_three_fails` |
| 43 | A truth cannot modify established veracity; a statement may remain undecidable in the truth | 406–407 | **False** for veracity in the situation (CH); true for theorems; a generic truth decides every statement | `Subject.veracity_modified`, `Subject.generic_decides` |
| 44 | Appendix 7: forcing equality for rank-0 names | 462–466 | Printed definition breaks the equivalence; the proof is correct for the disjunctive reading | `printed_proof_step_fails`, `ref_eq_iff_exists_forcesEq` |
| 45 | Appendix 11: the antichain criterion | 474–476 | Construction wrong, conclusion right by counting | `CCond.appendix11_gap`, `card_le_mul_of_cover` |
| 46 | Appendix 12: every antichain is denumerable | 477–479 | **Confirmed** (non-standard proof by length); example needs fresh triplets | `TCond.antichain_countable`, `TCond.printed_antichain_slip` |
| 47 | Negation in forcing is modal | 415 | Observation: true for strong forcing only; for density-closed forcing `¬¬A` is forced exactly where `A` is | `Subject.forces_not_not_iff` |
| 52 | The generic extension adds no ordinal | 384–386, 428, 475 | True; the proof on p. 385 only excludes the canonical name of a would-be new ordinal, and the rank bound for arbitrary names is the missing step | `Subject.ordinal_subset_nameRank`, `Subject.ordinals_exactly` |
| 53 | Cohen's theorem for every cardinal `δ > ω₁` in Badiou's order (`δ` first, then the extension); every cardinal of `S(♀)` comes from `S` | 420–428 | **Confirmed**; two slips: the summary's "any given cardinal of that extension" (p. 428, k) reverses its quantifiers, and p. 424 prints `>` where the construction gives `≥` | `Subject.errancy_of_excess_any`, `cohenAt_maintains_cardinals`, `cardinals_of_extension`, `errancy_of_excess_surpass`, `no_extension_surpasses_every_cardinal` |
| 54 | "The classic sets of active mathematics … are all constructible" is not a theorem; for the reals it is stronger than CH and false in Meditation 36's extension; the nominalist reason for the irrefutability of constructibility fails as a principle (irrefutability itself is right) | 289, 299–300, 303 | **False** as a claim about ZFC; true for whole numbers | `CH_of_reals_constructible`, `CH_of_powerset_omega_constructible`, `cohen_extension_has_nonconstructible_real`, `cohen_extension_powerset_not_constructible`, `VeqL_consistent` |
| 55 | Meditation 29 otherwise checks out; four slips (p. 298 "only one such part: {∅}"; p. 308 `L_{S(ω_α)}` for `L_{ω_{S(α)}}`, and `<` for `≤`; p. 311 the first inaccessible as "the πth") and Appendix 4 uses Replacement unstated | 298, 308, 311, 453–455 | Slips of exposition; conclusions right | `defPow_empty`, `L_one`, `birthL_succ`, `birthL_mem_lt`, `not_cardLt_powerset_succCardM`, `InL_of_ord` |
| — | The void, nature does not exist, infinity as a second decision, no event, the indiscernible exists and is not in `S`, names, nothing disappears, principle of inexistents, Appendices 8–10 | various | Verified as stated (Remarks R8, R9 for small slips) | Sections 21–27 |

**What it means.** The mathematics of *Being and Event* is in better shape
than that of *Logics of Worlds*. Its errors are local: a definition repaired
by its author (Finding 35), a characterization that runs in one direction
only (Finding 36), a missing non-emptiness clause (Finding 38), a
paraphrase of Easton that is too cautious (Finding 37), a misstated case in
the theory of forcing (Finding 42) and two appendix calculations that need
small repairs (Findings 44, 45). None of them touches the book's main
theses: the fundamental law of the subject and the independence of the
continuum hypothesis are theorems (Finding 41). The one claim with real
philosophical weight that fails is Meditation 35's "it is not possible to
modify the established veracity of a statement" (Finding 43): a truth can
change what is true in a situation, and Badiou's own doctrine of
disqualification needs it to. A second claim with weight is Meditation 29's
remark that the classic sets of active mathematics are all constructible,
which for the reals is stronger than CH and false in the generic extension
(Finding 54); the rest of that meditation checks out (Finding 55). Nothing like the amphiboly of Section 16
appears, and the reason is instructive: in pure set theory, identity is
extensional, and there is no gap between appearing identical and being
identical for an error to fall into. The amphiboly is a problem of the
Greater Logic, born where the second volume adds appearing to being.

Two results bear on the relation between the volumes. The excess of the
state does not depend on the prohibition of the event (Finding 39), so
Badiou's two great ontological facts, the excess of the state and the
impossibility of the event in being, are independent. And the generic part
of Meditations 33–34 is the regular-degree, Cohen-forcing structure that
reappears in *Logics of Worlds* as an atonic world (Section 13.3): the
binary tree of finite 0/1 series whose regular degrees have no points is
Badiou's own running example of conditions in Meditation 33. In the first
volume this structure produces a truth, the indiscernible part; in the
second, read as a transcendental, it is a world in which no body can treat a
point. The formalization makes the connection exact, and it is a natural
place for further work on how truths, defined in the first volume, can
appear in the worlds of the second (Section 19.1).

---

## Appendix A. Map from the text to the Lean code

| Badiou | Page | Lean | File |
|--------|------|------|------|
| Transcendental | 153–171 | `[Order.Frame T]` | `Transcendental.lean` |
| P.0, minimum, distributivity | 160–166 | `P0`, `minimum_unique`, `inf_envelope` | `Transcendental.lean` |
| Reverse, dependence | 167–172 | `reverse`, `dependence`, `reverse_eq_compl`, `dependence_eq_himp` | `Transcendental.lean` |
| Classical worlds | 183–190 | `classical_tfae` | `Transcendental.lean` |
| Function of appearing, Ax. Id.1–2 | 243–244 | `Appearing` | `Object.lean` |
| Existence `Ex` | 246 | `Appearing.E` | `Object.lean` |
| P.1 | 247 | `Appearing.P1` | `Object.lean` |
| Atom, Ax. α.1–2 | 248–249 | `Appearing.IsAtom`, `atomOf_isAtom` | `Object.lean` |
| Real atom, postulate of materialism | 250–251 | `IsReal`, `Materialist` | `Object.lean` |
| P.2 | 252 | `Appearing.P2` | `Object.lean` |
| Localization `a ⌠ p` | 253–254 | `loc`, `loc_isAtom`, `exists_loc_element` | `Object.lean` |
| Compatibility `‡`, P.3 | 255–256, 271–273 | `Compat`, `P3` | `Object.lean` |
| Order `<`, P.4 | 257–259 | `Le`, `P4`, `Le_refl`, `Le_trans`, `Le_antisymm` | `Object.lean` |
| P.5; `<` via localization | 260–261, 273–275 | `P5`, `Le_iff_loc` | `Object.lean` |
| P.6 | 262, 275–276 | `P6` | `Object.lean` |
| Lemma Ψ, lemma e(Ψ), P.7 | 263–266 | `lemmaPsi`, `P7` | `Object.lean` |
| Transcendental functor `F_A` | 289 | `Appearing.F` | `Functor.lean` |
| Lemmas D and B; restriction | 290, 293 | `lemmaD`, `lemmaB`, `restriction` | `Functor.lean` |
| Coherence = matching | 294 | `compat_iff_matching` | `Functor.lean` |
| Complete form of the onto-logy of worlds | 294–295 | `complete_form` | `Functor.lean` |
| Counterexample to uniqueness (the twins) | — | `Counterexample.W`, `materialist`, `not_unique` | `Functor.lean` |
| Sheaf of atoms (repair) | — | `Sec`, `res_mem`, `sheaf_condition`, `materialist_iff_sections` | `Sheaf.lean` |
| Closure of worlds; size of elements | 331–334 | `IsClosedWorld`, `card_lt_of_mem`, `two_pow_card_lt`, `aleph0_le_card` | `Worlds.lean` |
| Not inaccessible in the textbook sense | 334 | `not_inaccessible_vonNeumann` | `Worlds.lean` |
| Badiou's "inaccessible" (dictionary); `V_(ω+ω)` meets it; element-level bound | 333–334, 581 | `IsBadiouInaccessible`, `aleph0_badiouInaccessible`, `IsInaccessible.badiou`, `omega_omega_badiouInaccessible`, `closedWorld_element_bounds` | `Audit.lean` |
| Statement 40 false on Badiou's own definition: the world `H` | 334, 575, 581 | `Inaccessible.H`, `H_closed`, `card_lt_of_mem_H`, `card_H_le`, `κ_lt_card_H`, `statement40_false`, `exists_world_not_badiouInaccessible` | `Inaccessible.lean` |
| Kronecker object and the canonical classical exposition | 546–547 | `Kronecker.kronecker_not_materialist`, `Kronecker.star_strict` | `Audit.lean` |
| Formula 8 fails in a genuine event | 484–487 | `BodyEvent.isEvent`, `before_strict`, `trace`, `formula8_false_after_event` | `Audit.lean` |
| Points conserve the reverse of `µ` | 439–440 | `Point.map_compl_bot`, `Point.compl_imp_not` | `Audit.lean` |
| Relation, P.8–P.10 | 336–339 | `Relation`, `P8`, `P9`, `P10` | `Relation.lean` |
| Proper inexistent | 341–343 | `exists_inexistent`, `inexistent_atom`, `map_inexistent`, `twoInexistents_spec` | `Relation.lean` |
| Universal exposure (Lemmas 3–6) | 345–352 | `graphApp`, `graph_materialist`, `fst`, `snd`, `universal` | `Relation.lean` |
| Universal exposure is trivial: the source is a universal exponent, every universal exponent (the graph included) is isomorphic to it; every world is logically complete and has all small limits | 316–321, 340–341 | `Relation.domain_isUniversalExposition`, `logicallyComplete`, `objects_logicallyComplete`, `IsUniversalExposition.exists_inverse`, `Relation.toGraph`, `fst_comp_toGraph`, `toGraph_comp_fst`, `snd_comp_toGraph`, `graph_isUniversalExposition`, `World.hasLimits` | `Exposure.lean` |
| Lemma 1 fails: separation is free, products iff pairs, a closed world of any strong-limit size `κ > ℵ₀` without products; the repair by pairing; Badiou's pair is injective but separated from too small a set | 332–333, 345–346, 581 | `IsClosedWorld.mem_of_subset`, `Exposure.prod_closed_iff_pair_closed`, `Exposure.L`, `isClosedWorld_L`, `Exposure.M`, `IsClosedWorld.union`, `pair_not_mem_union`, `chain_mem`, `card_world`, `Exposure.exists_closedWorld_without_products`, `badiouInaccessible_world_without_products`, `inaccessible_world_without_products`, `graph_not_mem_world`, `graphSet_mem_of_pair_closed`, `bprod_mem_of_pair_closed`, `bpair_inj`, `bpair_mem_powerset`, `bpair_not_mem_badiouSet` | `Exposure.lean` |
| World as topos: no initial object | 295 | `withInexistent`, `no_initial_object` | `Topos.lean` |
| Strict reading of the postulate | 250–251 | `StrictMaterialist`, `strict_injective`, `strict_complete_form_unique`, `strict_inexistent_unique`, `strict_initial` | `Strict.lean` |
| Repaired topos claim: full, faithful, functorial | — | `toAtomMap`, `AtomMap.toRelation`, `toRelation_toAtomMap`, `toAtomMap_comp`, `point_initial_up_to_atoms` | `Repair.lean` |
| Repaired topos claim: essentially surjective | — | `FrameSheaf`, `toAppearing`, `E_eq`, `materialist`, `toSec_injective`, `toSec_surjective`, `FrameSheaf.strict` | `Completion.lean` |
| Territories are the canonical topology | 291, 294 | `frameTopology`, `mem_frameTopology`, `generate_mem_frameTopology`, `frameTopology_eq_canonical` | `FrameSite.lean` |
| "A world … is a Grothendieck topos": the four readings | 295, 538, 548 | `IsGrothendieckTopos`, `atomSheaves_isGrothendieckTopos`, `LitWorld.not_isGrothendieckTopos`, `StrictWorld.isGrothendieckTopos`, `World.equivSheaf`, `world_isGrothendieckTopos`, `world_equiv_canonical` | `WorldTopos.lean` |
| Sets indexed without the postulate; Badiou's p. 548 "isomorphism"; the Kronecker tactic | 546–548 | `IndexedSet`, `IndexedSet.equivSheaf`, `IndexedSet.isGrothendieckTopos`, `World.equivIndexed`, `IndexedSet.withInexistentIso`, `IndexedSet.star_eq_withInexistent`, `IndexedSet.kroneckerIso`, `kronecker_star` | `IndexedTopos.lean` |
| The functor and the topos structure | 289, 295 | `Appearing.atomSheaf`, `World.toSheaf`, `Relation.sheafHom`, `World.ofSheaf`, `World.isInitialPt`, `World.hasSubobjectClassifier` | `WorldTopos.lean` |
| Site, `A ∈ A` impossible | 366, 391 | `no_site`, `no_evental_multiple`, `site_not_stable` | `BookV/Site.lean` |
| Modification, consequence, real affection | 359, 370, 390–392 | `RegistersModification`, `conseq`, `ReallyAffects` | `BookV/Change.lean` |
| Fact, singularity, strong singularity | 372, 392–394 | `IsFact`, `IsSingularity`, `IsStrongSingularity`, `no_strong_singularity` | `BookV/Change.lean` |
| Table of the forms of change | 395 | `sublationValue_eq_compl`, `table_fact`, `table_singularity`, `table_fact_linear` | `BookV/Change.lean` |
| Event as passage between indexings | 394 | `Change`, `IsEvent`, `IsEvent.absolutizes`, `isEvent_iff` | `BookV/Event.lean` |
| Destruction | 378–379, 395–396 | `IsEvent.destruction`, `IsEvent.not_enrichment`, `IsEvent.destruction_of_strict`, `IsEvent.destruction_beyond_site` | `BookV/Event.lean` |
| Event without death; only the site dies | — | `NoDeath.no_death`, `Swap.only_site_dies` | `BookV/Event.lean` |
| Partial sublation | — | `sublationDegree`, `partialSublation_iff`, `PartialExample` | `BookV/Graded.lean` |
| Recasting the transcendental | 394 | `Recast`, `pure_not_event`, `point_singularity` | `BookV/Recast.lean` |
| Point | 438 | `BookVI.Point`, `equivFrameHom` | `BookVI/Points.lean` |
| Exercises 1–2, Lemma 1 | 439, 444 | `Point.mono`, `Point.not_bot`, `Point.top`, `Point.not_compl` | `BookVI/Points.lean` |
| Reverse not conserved | 439–440 | `Chain3.reverse_not_conserved` | `BookVI/Points.lean` |
| Positivation, interior, A-int1–4 | 441–443 | `pos`, `Int`, `int1`–`int4`, `interior_eq_Int`, `int3_needs_closure` | `BookVI/Points.lean` |
| Isolates; atonic theorem | 444–446 | `lemma2`–`lemma4`, `isolate_of_point`, `atonic_of_no_isolate`, `ofIsolate` | `BookVI/Points.lean` |
| Tensed worlds | 422, 446–447 | `card_isolates_lt`, `not_tensed_of_finite`, `powerset_not_tensed`, `tensed_of_infinite_chain` | `BookVI/Points.lean`, `BookVI/Tensed.lean` |
| Body, incorporation, formulas 1–7 | 483–487 | `Incorporated`, `body`, `incorporated_iff_le`, `body_compat`, `self_isEnvelope_body` | `Body.lean` |
| Formula 8 | 486–487 | `BodyCounterexample.formula8_false`, `body_max_atom` | `Body.lean` |
| Efficacious part, organ | 488–490 | `efficacious`, `organ_mem_efficacious`, `organ_ill_defined`, `TreatsPoint`, `treatsPoint_iff_forall` | `Body.lean` |
| Atonic worlds exist; classicization | 420, 444–446 | `regularCBA`, `regular_atonic`, `Tree.atonic`, `atonic_iff_no_isolate`, `Tree.classicization_kills_points` | `BookVI/Atonic.lean` |
| Enough points; classical point spaces | 414–415, 441 | `enoughPoints_iff`, `enoughPoints_iff_atomic`, `classical_Int_eq`, `classicalRepr`, `Tree.not_discrete` | `BookVI/Spatial.lean` |
| The connectives are conjunction, union, dependence and reverse; classical worlds are Boolean toposes; nothing can be said of an inexistent | 175–178 | `TruthMap`, `subobjectOrderIso`, `himp_val`, `compl_val`, `chiMap_inf`, `chiMap_sup`, `chiMap_subobjectHImp`, `chiMap_subobjectCompl`, `connectives_val`, `chiMap_val_of_bot`, `excludedMiddle_iff`, `excludedMiddle_val` | `WorldLogic.lean` |
| Formulas: Kripke–Joyal forcing; the protocol for `(∀x)(∃y)(∀z) ℜ`; the literal clauses reverse "everything exists" and "something does not exist" | 181–182, 208, 343 | `Formula`, `tupleSheafIsLimit`, `sem`, `force`, `chiMap_sem_val`, `eval`, `force_eltTuple`, `sentence_val`, `eval_example`, `evalLiteral`, `eval_everythingExists`, `evalLiteral_everythingExists`, `eval_somethingInexists`, `evalLiteral_somethingInexists` | `WorldFormulas.lean` |
| Equality: `Id` is the truth value of `a = b`; existence as self-identity; graded Leibniz law and Ax. α.1 for every formula; the law of identity in the topos and read literally; global truth values ordered as `T` | 243–259 | `eqSubobject`, `le_chiMap_eq_iff`, `chiMap_eq_eltTuple`, `relVal_of_eq`, `eval_selfEq`, `eval_existsEq`, `compat_iff_chiMap_eq`, `atomOf_eq_iff_chiMap_eq`, `eval_inf_IdTuple`, `eval_isComponent`, `eval_eq_of_IdTuple_eq_top`, `eval_lawOfIdentity`, `evalLiteral_lawOfIdentity`, `eval_someNonSelfIdentical`, `evalLiteral_someNonSelfIdentical`, `subobjectTerminalOrderIso` | `WorldEquality.lean` |
| Formulas over several objects: products of different objects, many-sorted formulas, forcing and protocol, totality | 181–182, 337 | `ctxSheaf`, `ctxSheafIsLimit`, `Formula`, `sem`, `chiMap_sem_val`, `force_eltTuple`, `sentence_val`, `totality`, `eval_totality` | `WorldSorts.lean` |
| Relations are the total functional predicates (up to atoms); predicates as degree assignments; the postulate on the target is needed; literal totality is `µ` | 301, 327, 336–342 | `tupleVal_inf_IdTuple`, `predicateEquiv`, `subobjectPredicateEquiv`, `eqSorted`, `chiMap_eqSorted_pair`, `graphSubobject`, `graphSubobject_eltTuple`, `functionality`, `eval_functionality`, `graph_total`, `graph_functional`, `exists_relation_of_functional`, `functional_iff_graph`, `graphSubobject_eq_iff`, `sem_eq_top_iff`, `functional_iff_graph_sem`, `materialism_needed`, `fullPoint_not_materialist`, `literal_totality` | `WorldRelations.lean` |
| Quantifiers: "there exists" is the envelope; "for all" is `Π_a (Ea ⇒ P(a))`, not `ΠA_P` | 175, 178–181 | `existsMap_le_iff`, `le_forallMap_iff`, `chiMap_exists`, `le_subobjectForall_iff`, `existsGlobal`, `forallGlobal`, `propertyEquiv`, `existsGlobal_property`, `forallGlobal_property`, `iInf_property_eq_bot`, `forallGlobal_existence` | `WorldQuantifiers.lean` |
| The world's object of truth values is its transcendental | 171–176, 537 | `transcendentalSheaf`, `closedSieveEquiv`, `transcendentalIso`, `omegaIso`, `truth_comp_omegaIso`, `transcendentalClassifier`, `le_χ_iff`, `χ_eq_top_iff`, `χ_inter`, `globalTruthValues`, `World.truthValues`, `transcendentalSheaf_Id`, `dependenceAppearing_not_materialist` | `TruthValues.lean` |
| Points of the topos are Book VI's points; enough points | 416, 438–439, 444 | `SitePoint.toPoint`, `SitePoint.ofPoint`, `SitePoint.toPoint_ofPoint`, `SitePoint.ofPointToPointIso`, `SitePoint.isEmpty_iff`, `SitePoint.hasEnoughPoints_iff`, `Tree.site_isEmpty_point`, `Tree.world_not_hasEnoughPoints`, `chain_hasEnoughPoints`, `classical_hasEnoughPoints_iff` | `ToposPoints.lean` |
| Book VI points in Book VII; "the world must not be atonic" | 474 | `Point.toPointLike`, `no_treatment_of_atonic` | `BookVI/Bodies.lean` |
| Mathemes; dominant instance, unconscious, destinations | 49–63 | `Matheme.faithful`, `reactive`, `obscure`, `body_double_bar`, `destinations`, `faithful_mem_reactive`, `obscure_dearticulates` | `BookI/Matheme.lean` |
| Present as predicate; negation of the trace | 52–61, 453 | `presentDeg_eq_E`, `mem_body_iff_conseq`, `eval_negTrace_imp`, `obscure_indep_body`, `furet_top` | `BookI/Semantics.lean` |
| Treating a point; the present | 52, 488–491, 592 | `Treats`, `treatsPoint_vacuous`, `exists_body_elem`, `treats_iff_of_strict`, `present_indep`, `Powerset3.not_treats` | `BookI/Present.lean` |
| Traces of the truth procedures | 72–77 | `art_trace_iff`, `art_trace_isEvent`, `love_lower_inexists`, `love_event` | `BookI/Traces.lean` |
| Five conditions; decreasing generality | 490–491 | `NotAtonic`, `NotStable`, `Consequential`, `Active`, `Organic`, `organic_active`, `active_consequential`, `consequential_event`, `active_notAtonic` | `BookI/Conditions.lean` |
| Independence of the five conditions | — | `canonicalEvent`, `Independence.fails_atonic`, `fails_stable`, `fails_inconsequential`, `fails_inactive`, `fails_inorganic`, `all_hold` | `BookI/Conditions.lean` |
| The dead are incorporated | 581 | `inexistent_mem_body` | `BookI/Conditions.lean` |
| Conditions under the strict postulate | 491 | `consequential_iff_of_strict`, `active_iff_of_strict`, `organic_iff_of_strict` | `BookI/Conditions.lean` |
| The argument for organs; "some truths are always possible" | 491 | `p491_first_step_false`, `p491_second_step_false`, `boolean_treatable_iff`, `linear_treatable_iff`, `ENat_no_truth` | `BookI/Conditions.lean` |
| "What is it to live?" | 507–514 | `Lives`, `Lives.mem_body`, `Lives.ne_trace`, `Lives.exists`, `lives_iff_of_strict`, `life_possible_iff`, `classical_nobody_lives`, `chain_one_lives` | `BookI/Conditions.lean` |
| `⇒` is forcing; the world of conditions; regular degrees and atonicity; a truth is a point of the information; one trace is not generic; the event does not fix the measure; errancy needs infinite `A` | 69–72, 586 | `value_imp`, `value_not`, `value_all`, `nameEq_self`, `namesAppearing`, `filterPoint`, `filterPoint_value`, `trace_imp_eq_top_iff`, `veridical_of_trace`, `trace_imp_before`, `trace_imp_after`, `errant_iff`, `value_isRegular`, `split_of_choice`, `regular_world_atonic`, `generic_point_not_a_statement_point`, `principal_filter_not_generic`, `generic_not_named`, `cohen_value_not_CH`, `cohen_value_CH`, `cohenAt_value_not_CH`, `cohen_trace_fixes_measure`, `cohen_point_fixes_measure`, `forcing_notions_differ`, `state_exceeds`, `finite_measure`, `measure_cofinality`, `measure_ne_aleph_omega` | `BookI/PoliticalTrace.lean` |
| Resurrection: carrying a point along a change of world, the coatom criterion, the new event is irrelevant, the three-place counterexample and the cycle | 62–67 | `carry`, `carry_id`, `carry_comp`, `resurrects_iff_coatom`, `reincorporates_iff`, `reincorporates_indep`, `no_resurrection_of_truthless`, `no_resurrection_of_three_coatoms`, `no_resurrection_of_no_coatom`, `twoPlace_treatable`, `no_resurrection_into_three_places`, `occultation_and_return`, `occultation_and_return_treats`, `canonical_treats_iff`, `generic_not_named` | `BookI/Resurrection.lean` |
| The postulate's two halves, clones of the trace, the present under existence alone, the repaired reading, doubling, bodies without existence, restriction and gluing, atomism by construction | 250–251, 487, 534–535 | `Separated`, `strictMaterialist_iff`, `NoClone`, `noClone_iff`, `noClone_of_treats`, `not_treats_of_clone`, `treats_iff_of_materialist`, `organic_iff_of_materialist`, `active_iff_of_materialist`, `consequential_iff_of_materialist`, `present_dichotomy`, `life_possible_iff_of_materialist`, `efficaciousR`, `TreatsR`, `treatsR_iff`, `thicken_not_separated`, `thickenIso`, `doubled_chain`, `not_treats_thicken`, `treated_not_treatable`, `treatable_not_treated`, `treatable_of_treats_of_localizes`, `not_lives_of_localizes`, `classical_nobody_lives_of_localizes`, `World.hom_ext_atoms` | `BookI/PostulateSplit.lean` |
| The protocol needs no postulate | 181–182, 548 | `isAtom_apply_eq_iSup`, `res_atom_eq`, `TruthMap.val_res`, `force_eltTuple'`, `sentence_val'` | `WorldProtocol.lean` |
| Translation along a frame homomorphism: geometric statements travel, positive ones gain, denials and infinite "for all" do not; complete Heyting homomorphisms keep the logic; Boolean sources are complete Heyting | 66–67, 107, 168, 171–172, 181 | `Appearing.translate`, `translate_id`, `translate_comp`, `evalR_translate_of_geom`, `le_evalR_translate_of_pos`, `force_translate_of_geom`, `le_force_translate_of_pos`, `sentence_translate_of_geom`, `dependence_carried`, `sentence_carried_of_pos`, `PreservesLogic.map_himp`, `PreservesLogic.map_iInf`, `preservesLogic_iff`, `evalR_translate_of_completeHeyting`, `isCompleteHeyting_of_boolean` | `WorldTranslation.lean` |
| The counterexamples: "not", "not not", infinite "for all" | 107, 168, 181 | `chainHom`, `neg_not_kept`, `double_neg_truth_lost`, `finiteHom`, `forall_not_kept` | `WorldTranslationExamples.lean` |
| The stalk of a translated object; carried truths decide geometric statements; invariants travel, the present does not | 65–67, 76, 520–521 | `Stalk`, `stalk_translate`, `identified_iff`, `stalk_geom`, `stalk_pos`, `invariants_travel_but_not_the_present` | `BookI/TranslationPoints.lean` |
| Which worlds admit a truth: the coatom criterion, the two obstructions, finite worlds, `T₁` spaces, the grid | 433, 488–491, 513–514 | `treatable_iff_coatom`, `not_treatable_of_no_coatom`, `not_treatable_of_three_coatoms`, `coatom_sup_eq_top`, `coatom_eq_of_affirmed`, `nobody_lives_of_three_coatoms`, `nobody_lives_of_no_coatom`, `treatable_of_isolated`, `treatable_of_two_coatoms`, `truth_iff_of_enoughPoints`, `exists_point_of_not_le`, `enoughPoints_of_wellFoundedLT`, `finite_truth_iff`, `finite_life_possible_iff`, `placePoint`, `isCoatom_coPlace`, `coPlace_injective`, `t1_no_truth`, `t1_truth_iff`, `Grid.treatable` | `BookI/TruthWorlds.lean` |
| Which worlds admit a truth, completely: points are prime degrees, the classification, three degrees, products, a new maximum, the two infinite counterexamples | 438–445, 491, 508 | `infPrime_zeroEnv`, `pointOfPrime`, `pointEquivPrime`, `infPrime_of_isCoatom`, `admitsTruth_iff_pair`, `admitsTruth_iff`, `IsolatedTopOverPoint`, `CoveredByTwoCoatoms`, `life_possible_iff_classification`, `not_admitsTruth_of_three`, `not_hasIsolatedTop_prod`, `admitsTruth_prod_iff`, `not_admitsTruth_pi`, `admitsTruth_grid`, `admitsTruth_bool_prod`, `not_admitsTruth_cube`, `admitsTruth_newTop_iff`, `not_admitsTruth_newTop_atonic`, `exists_intermediate_of_treatable`, `atMostTwoCoatoms_of_treatable`, `not_isCoatomic_two_two`, `not_admitsTruth_two_two`, `atonic_two_two`, `newTop_atonic_prime`, `not_enoughPoints_newTop_atonic`, `atonic_newTop` | `BookI/TruthClassification.lean` |

**Being and Event** (pages of the Feltham translation; files in
`BeingAndEvent/`).

| Badiou | Page | Lean | File |
|--------|------|------|------|
| The void; no set of all sets | 48, 68, 86 | `void_unique`, `void_subset`, `eq_void_of_subset_all`, `russellPart`, `russellPart_notMem`, `no_universal_multiple`, `no_russell_multiple` | `Void.lean` |
| Normal, singular, excrescent; point of excess | 84–85, 99 | `Normal`, `Singular`, `Excrescent`, `normal_or_singular`, `point_of_excess`, `self_excrescent`, `russellPart_eq_self`, `state_not_subset`, `card_lt_card_state` | `Excess.lean` |
| Nature; nature does not exist | 133–140 | `normalSituation_iff_isTransitive`, `natural_iff_isOrdinal`, `natural_trichotomy`, `natural_minimal`, `Natural.void_mem`, `nature_does_not_exist` | `Nature.lean` |
| Infinity as a second existential seal | 152–157 | `exists_limit`, `HF`, `hf_powerset`, `hf_replacement`, `not_hf_of_limit`, `Limit.numeral_mem` | `Infinity.lean` |
| Sites, history, foundation, the event | 175–189 | `IsSite`, `Historical`, `Founding`, `exists_founding`, `not_historical_of_natural`, `historical_or_void_mem`, `isSite_singleton`, `not_isSite_succ`, `foundedByVoidAlone_of_isTransitive`, `Natural.hereditarily_foundedByVoidAlone`, `voidFoundedNonNatural_spec`, `isEventAt_iff`, `no_event` | `Site.lean` |
| Cantor, König, Easton | 279–280 | `easton_cantor`, `easton_monotone`, `easton_koenig`, `continuum_ne_aleph_omega`, `koenig_of_succ`, `aleph_omega_one_not_succ`, `aleph_omega_one_meets_koenig` | `Excess.lean` |
| Conditions, correct parts, dominations, the generic | 364–375 | `ChoicePrinciple`, `IsCorrect`, `IsDomination`, `IsGeneric`, `isDomination_iff_isCofinal`, `IsCorrect.compl_isDomination`, `IsGeneric.notMem`, `no_absolute_generic`, `exists_generic`, `exists_indiscernible`, `isCorrect_empty`, `IsCorrect.bot_mem` | `Generic.lean` |
| Finite 0/1 series; the new real | 365–371 | `choicePrinciple`, `endsInOne_isDomination`, `beginsWithOne_not_isDomination`, `onlyOnes_isCorrect`, `realOf`, `exists_new_real` | `Series.lean` |
| Names and referents | 376–383 | `Name`, `ref`, `mem_ref`, `rankZero`, `check`, `ref_check`, `genericName`, `ref_genericName_injective` | `Names.lean` |
| Fundamental law of the subject; definability; negation; three cases | 410–416 | `Subject.fundamental_law`, `Subject.forces_iff_forall_generic`, `Subject.forces_definable`, `Subject.forces_not_iff`, `Subject.forces_not_not_iff`, `Subject.forces_one_iff`, `Subject.not_forceable_iff`, `Subject.printed_case_three_fails`, `Subject.forceable_not_forced_iff` | `Subject.lean` |
| Consistency, theorem or undecidable, CH independent, cardinals maintained | 416–427 | `Subject.axioms_forced_by_one`, `Subject.generic_extension_models_ZFC`, `Subject.consistent_of_veridical`, `Subject.theorem_or_undecidable`, `Subject.CH_independent`, `Subject.errancy_of_excess`, `Subject.cohen_maintains_cardinals` | `Subject.lean` |
| Meditation 35: veracity modified; generic truth decides; nothing disappears; principle of inexistents | 406–409 | `Subject.veracity_modified`, `Subject.undecidable_of_forced_both`, `Subject.generic_decides`, `Subject.decide_dense`, `Subject.nothing_disappears`, `Subject.principle_of_inexistents` | `Subject.lean` |
| Appendix 7: rank-0 names | 462–466 | `ref_eq_of_forcesEq`, `converse_empty`, `printed_proof_step_fails`, `ref_eq_iff_exists_forcesEq`, `Series.printed_converse_fails`, `Series.bot_not_forces_self` | `RankZero.lean` |
| Appendix 8: quasi-completeness of `S(♀)` | 466–470 | `Name.countable_image_ref`, `Name.isTransitive_image_ref`, `Name.ref_unionName`, `Name.sna_slip`, `Name.exists_sna_of_mem_ref` | `Extension.lean` |
| Appendices 9–12: Cohen's conditions, the collapse, antichains | 420–426, 471–479 | `TCond.incompatible_iff`, `TCond.exists_generic_parts`, `CCond.exists_generic_onto`, `CCond.appendix11_gap`, `card_le_mul_of_cover`, `TCond.antichain_countable`, `TCond.printed_antichain_slip`, `TCond.exists_infinite_antichain` | `CohenConditions.lean` |
| The generic extension adds no ordinal; ordinals of `S(♀)` are the images of those of `S` | 384–386, 428, 475 | `Subject.ordinal_subset_nameRank`, `Subject.ordinals_exactly`, `Subject.exists_ordinal_embed`, `Subject.ordinals_persist` | `Ordinals.lean` |
| Cohen's theorem for every cardinal; cardinals maintained and exactly those of `S`; strict version; no extension exceeds all its cardinals | 420–428 | `cohenPosetAt`, `cohenPosetAt_ccc`, `cohenAt_models_not_CH`, `errancy_of_excess_any`, `cohenAt_maintains_cardinals`, `cardinals_of_extension`, `errancy_of_excess_surpass`, `no_extension_surpasses_every_cardinal`, `exists_cardinal_not_le_parts` | `Subject.lean`, `ZFCForcing/Cohen/CohenForcing.lean` |
| Constructible universe: `D(a)`, `L_α`, irrefutability of `V = L`, foundation and choice from the levels, absoluteness, `L ⊨ CH`; the reals and constructibility | 296–309, 453–455 | `defPow_empty`, `L_one`, `birthL_succ`, `birthL_mem_lt`, `InL_not_mem_self`, `wellFounded_L_of_ordinals`, `not_cardLt_between`, `not_cardLt_powerset_succCardM`, `VeqL_consistent`, `val_sUnionM`, `isCardinalM_L_of_isCardinalM`, `CH_of_reals_constructible`, `CH_of_powerset_omega_constructible`, `cohen_extension_has_nonconstructible_real`, `cohen_extension_powerset_not_constructible`; library: `L_M`, `InL_of_ord`, `LModel_models_ZFC`, `LModel_models_axChoice`, `LModel_models_CH` | `Constructible.lean`, `ConstructibleReals.lean`, `ZFCForcing/Constructible/` |
| Forcing library (not ours): countable models of ZFC, Kunen's forcing, truth lemma, Cohen and `L` | — | `Forces`, `ForcingExt`, `ZFC_consistent` | `ZFCForcing/` (Chucheng Xiang, `zfc-forcing-lean`, Apache 2.0) |

## Appendix B. Checking the results yourself

The repository builds with `lake build` (Lean 4 and Mathlib, versions pinned
in `lean-toolchain` and `lake-manifest.json`). A file that compiles with no
`sorry` is a complete proof of everything in it. To see which axioms a
theorem uses:

```lean
#print axioms LogicsOfWorlds.Appearing.P7
#print axioms LogicsOfWorlds.Counterexample.not_unique
```

Every result in this paper uses only Lean's standard axioms
(`propext`, `Quot.sound`, `Classical.choice`).

Quotations in this paper were checked against the text of the Continuum
edition. Badiou's symbols have been transcribed as closely as plain text
allows; for example `F_A` stands for his `FA` with subscript `A`, and
`Ø_A` for his proper inexistent `ØA`.

**Acknowledgement.** Sections 26 and 27 rest on the forcing library
`zfc-forcing-lean` by Chucheng Xiang (Apache License 2.0), vendored in
`ZFCForcing/` with its provenance and licence. Its countable models of ZFC,
forcing relation, truth and definability lemmas, generic extensions, Cohen
forcing and constructible universe are entirely its author's work; this
project adds only the translation of Badiou's claims into its terms and the
checks of his own calculations.
