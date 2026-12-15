*Folded into paper.md, Sections 14.5 and 14.6 (Findings 32–34) (2026-12-15).*

# The five conditions for a truth, and "What is it to live?"

*Notes for the paper editor. Lean file: `LogicsOfWorlds/BookI/Conditions.lean`
(it builds on `BookI/Present.lean`, see `book1-subject.md`). Everything
compiles with no `sorry`; `#print axioms` shows only the standard axioms.*

## 1. What Badiou says

At the end of the formal theory of the body (Book VII, Section 3), Badiou asks
"what are the chances, supposing an event, that a body arise, which is capable
of treating a point?" (p. 490). His answer is a list of five conditions, "in an
order of decreasing generality" (p. 490):

1. "The transcendental of the world is such that there exist points": the
   world must not be **atonic**.
2. "There must be an event": not **stable**.
3. "There must exist enough elements of the site which are incorporated into
   the evental present … in order for there to constitute itself—over and
   above `ε` itself—a coherent body": not **inconsequential**.
4. "Given a point `φ`, there must exist elements `x` other than `ε` that decide
   `φ`": not **inactive**.
5. "The envelope of the efficacious part `C_φ` must differ from `ε`": not
   **inorganic**.

"This system of five conditions imposes very rigorous criteria. … This
elucidates why the creation of a truth—which requires the treatment of at least
one point—is rather rare" (p. 491). He then argues that it is nevertheless
always possible:

> "the `x`'s that compose `C_φ`—all of which differ from `ε` …—cannot have the
> maximal degree of existence. Accordingly, their envelope is not forced to
> have the maximum value `M`, which would dictate that it be equal to `ε`. The
> possibility that there exists an organ for the point `φ` is thus real. …
> When it comes to the body that bears their subjective form, some truths are
> therefore always possible." (p. 491)

The Conclusion, "What is it to live?", turns these conditions into an ethics.
"To live is thus an incorporation into the present under the faithful form of
a subject" (p. 508). One must "enter into its composition, to become an active
element of this body" (p. 508); "it is thus required that the world not be
atonic" (p. 508). It ends on a promise: "Every human animal can tell itself
that it is ruled out that it will encounter always and everywhere atonicity,
the inefficiency of the body or the dearth of organs capable of treating its
points. … To live is possible" (pp. 513–514).

## 2. What we formalized

Each condition is a predicate on an event (`BookV.Change`) and a Book VI point:
`NotAtonic`, `NotStable`, `Consequential`, `Active`, `Organic`. "Treating a
point" is `BookI.Treats` (nonempty efficacious part plus an organ up to atoms).

### 2.1 What checks out: the order of decreasing generality

Organic ⇒ active ⇒ consequential ⇒ an event, and active ⇒ not atonic
(`organic_active`, `active_consequential`, `consequential_event`,
`active_notAtonic`). The chain is strict. For each condition there is a world in
which every earlier condition holds and that one fails (namespace
`Independence`), each over a different transcendental, using the event
`canonicalEvent T` that exists over every nontrivial `T` (the transcendental
appearing in itself, with `M` and `µ` swapped before the event):

| Fails | World | Lean |
|---|---|---|
| 1 (atonic) | The regular degrees of the binary tree (Book VI thread's atonic world); it still has an event and a consequential body | `fails_atonic` |
| 2 (stable) | The two-valued world, which has a point, with a change that is not an event | `fails_stable` |
| 3 (inconsequential) | The two-valued world with an event: the body has nothing but `ε` and the dead | `fails_inconsequential` |
| 4 (inactive) | The chain `0 < 1 < 2` with the point "is the degree maximal?" | `fails_inactive` |
| 5 (inorganic) | `𝒫({0,1,2})` with the point "contains 0" | `fails_inorganic` |
| none | The chain `0 < 1 < 2` with the point "at least 1" | `all_hold` |

So Badiou's five conditions are genuinely five, and his ordering is right.

### 2.2 Finding: the body contains the dead

Every inexistent element is incorporated: if `Ex = µ` then `Id(x, ε) = µ = Ex`
(`inexistent_mem_body`). Badiou's definition of the body, "all the elements of a
site which incorporate themselves to an evental present" (p. 581), therefore
always includes every element that does not appear at all, including the
element that died in the event (Book V's destruction). Condition 3 has to be
read as asking for an *existing* element other than `ε`, and we define it that
way. The Conclusion's "active element" makes the same distinction: the dead
are incorporated but never live (`Lives.exists`).

### 2.3 Finding: under the postulate, conditions 3–5 concern only the transcendental

This extends the main Book I result (`treats_iff_of_strict`). When the world
after the event obeys the strict postulate of materialism:

* it is consequential iff `T` has a degree strictly between `µ` and `M`
  (`consequential_iff_of_strict`), i.e. iff `T` is not two-valued;
* it is active for `φ` iff some non-maximal degree affirms `φ`
  (`active_iff_of_strict`);
* it is organic for `φ` iff `φ` is treatable, i.e. the non-maximal degrees that
  affirm `φ` have a supremum below `M` (`organic_iff_of_strict`).

None of these mentions the body, the site or the event. Under the postulate
Badiou assumes, the "very rigorous criteria" are criteria on the
transcendental and the point; the body adds nothing.

### 2.4 Finding: the p. 491 argument fails at both steps

* **First step**: "the `x`'s that compose `C_φ` … cannot have the maximal
  degree of existence." This is formula 8 again, false in general
  (`p491_first_step_false` reuses the Book VII counterexample). It is true
  under the strict postulate.
* **Second step**: "Accordingly, their envelope is not forced to have the
  maximum value `M`." This does not follow, because a supremum of non-maximal
  degrees can be maximal. In the strict world `𝒫({0,1,2})` with the point
  "contains 0", no element of `C_φ` exists maximally, and yet every envelope of
  `C_φ` exists maximally (`p491_second_step_false`): `{0,1}` and `{0,2}` are
  both in `C_φ`, and their union is everything.

### 2.5 Finding: "some truths are always possible" is false

We can now say exactly which worlds admit a truth, for two large families of
transcendentals.

* **Classical worlds.** A complete Boolean algebra has a treatable point iff
  it is the four-element algebra `{µ, a, ¬a, M}`, i.e. `𝒫({0,1})`
  (`boolean_treatable_iff`). The proof: if `φ` is treatable, the supremum `s` of
  its non-maximal affirmations is itself affirmed, both `s` and `¬s` turn out to
  be atoms, and every degree is then `µ`, `s`, `¬s` or `M`. So in every other
  classical world, atomic or not, finite or infinite, however many points it
  has, no point is ever treated by any strict body. Classical worlds are
  Badiou's own examples throughout Book II (the "classical" worlds of
  pp. 183–190).
* **Linear worlds.** If the transcendental is a chain, a point is treatable iff
  some non-maximal degree affirms it and `M` is not the supremum of the degrees
  below it (`linear_treatable_iff`): truths require the maximum to be isolated
  from below. In `ℕ ∪ {∞}` no point is ever treated (`ENat_no_truth`), and the
  same argument covers any chain in which `M` is a limit, such as the real
  interval `[0, 1]`.

So the claim that "some truths are … always possible" (p. 491) is false: there
are whole classes of worlds, with points, events and rich bodies, in which no
truth can be created. What the formalization supports instead is the weaker
statement that truths are possible *in some worlds* (`all_hold`,
`chain_one_lives`).

### 2.6 What is it to live?

`Lives W ε y` says that `y` is an active element of the body for some point the
body treats ("to become an active element of this body", p. 508). Then:

* the living are incorporated, differ from the trace, and exist
  (`Lives.mem_body`, `Lives.ne_trace`, `Lives.exists`). The trace itself never
  lives, which matches Badiou's remark that `ε` has only "an indifferent
  efficacy" (p. 488);
* **under the strict postulate, whether an incorporated element lives depends
  only on its degree of existence**: `y` lives iff `Ey` affirms some treatable
  point (`lives_iff_of_strict`);
* life is possible in a world iff its transcendental has a treatable point
  (`life_possible_iff`). In particular nobody lives in any classical world
  other than the four-element one (`classical_nobody_lives`), and in the chain
  `0 < 1 < 2` the element of degree 1 lives (`chain_one_lives`).

*Implications.* The Conclusion's promise that "it is ruled out that it will
encounter always and everywhere atonicity, the inefficiency of the body or
the dearth of organs" (p. 513) is a claim about which transcendentals the
worlds we inhabit have. The formalization shows that the "dearth of organs" is
not ruled out by anything in the theory: it is the normal case for classical
worlds, and for any world whose maximum is approached by smaller degrees. If
the claim is to hold, the worlds a human animal passes through must include
some whose transcendental is non-classical and whose maximum is isolated from
below. Badiou gives no argument that this is so. Two further points follow.
First, whether a given person "lives" depends, under the postulate, only on how
intensely they appear in the world, not on what they do in the body; this sits
badly with the Conclusion's insistence on incorporation as a decision.
Second, the postulate of materialism is doing a great deal of hidden work: it
saturates every body with elements of every degree, which is what removes the
body from the conditions. Testing Veilahti's split of the postulate here is the
natural next step.

## 3. Summary of new findings

| Finding | Where | Severity |
|---|---|---|
| The body always contains every inexistent element; "inconsequential" and "active element" must exclude the dead | pp. 490, 508, 581 | Definitional gap |
| Under the strict postulate, conditions 3–5 depend only on the transcendental and the point | p. 490 | Substantive; extends `treats_iff_of_strict` |
| The p. 491 argument for the possibility of organs fails at both steps (formula 8; a supremum of non-maximal degrees can be maximal) | p. 491 | Real error in an argument |
| "Some truths are always possible" is false: a classical world admits a truth iff it is the four-element algebra; a linear world iff its maximum is isolated from below | pp. 491, 513–514 | Real error in a stated claim |
| Under the strict postulate, whether an incorporated element "lives" depends only on its degree of existence | pp. 508–514 | Implication for the Conclusion |

## 4. Map from the text to the Lean code

| Badiou | Page | Lean |
|---|---|---|
| Five conditions | 490 | `NotAtonic`, `NotStable`, `Consequential`, `Active`, `Organic` |
| Decreasing generality | 490 | `organic_active`, `active_consequential`, `consequential_event`, `active_notAtonic` |
| Independence | — | `Independence.fails_*`, `Independence.all_hold`, `canonicalEvent` |
| The dead are incorporated | 581 | `inexistent_mem_body` |
| Conditions under the postulate | 490 | `consequential_iff_of_strict`, `active_iff_of_strict`, `organic_iff_of_strict` |
| The p. 491 argument | 491 | `p491_first_step_false`, `p491_second_step_false` |
| "Some truths are always possible" | 491 | `boolean_treatable_iff`, `linear_treatable_iff`, `ENat_no_truth` |
| To live | 507–514 | `Lives`, `lives_iff_of_strict`, `life_possible_iff`, `classical_nobody_lives`, `chain_one_lives` |
