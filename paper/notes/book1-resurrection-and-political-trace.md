*Folded into paper.md, Section 15.5 (Findings 56–60), with cross-references in Sections 15.4, 17.1, 19.1, 26 and Appendix A (2026-12-15).*

# Book I: resurrection and the political trace (Logics of Worlds, pp. 62 to 76), read with forcing

*Note for the paper (not yet folded in). Lean files: `LogicsOfWorlds/BookI/PoliticalTrace.lean` and
`LogicsOfWorlds/BookI/Resurrection.lean`. The first of them is the first file of the Logics of Worlds
library to import the Being and Event library (`BeingAndEvent/Subject.lean`, and through it the
vendored forcing library). They close the two items of ROADMAP Milestone 10 that were still open and
assigned, "Resurrection" and "Political trace"; the third (re-testing the present under Veilahti's
split of the postulate) is untouched. ROADMAP Findings 49 to 53; the paper's editor decides the paper
numbers (the next free one is 56). Page numbers are the printed pages of the Logics of Worlds PDF, and
every quotation was checked against its text. Every declaration depends only on `propext`,
`Classical.choice` and `Quot.sound`.*

## 1. What Badiou says

### 1.1 The political trace (pp. 69 to 72, with pp. 357, 549 and 586)

Book I sorts subjects by the type of truth they serve. For politics, "the world exposes a variant of
the gap between the state and the affirmative capacity of the mass of people, between A
(presentation) and St (A) (representation)" (p. 72). The distance between the power of the state and
people's affirmative thinking "possesses the characteristic of being errant or without measure"
(p. 69); the power of the state "is devoid of any fixed measure. It is like a superpower without a
concept" (p. 70). If the event is political, its site "is a local disruption of
the relation between the mass of people and the state. What endures from such a site is a trace, a
fixed measure of the power of the state, a halting-point (for thought) to the errant character of this
power" (p. 70). In symbols: "if the event has as its trace a fixed measure of this superpower, say:
(Pow (St (A)) = α) then every body referred to ε is the bearer of a political subjective formalism"
(p. 70). The typology repeats it in one line: "The superpower of St (A) is errant. The event fixes it:
ε ⇒ {St (A) = α}" (p. 72). The revolt of Spartacus "leaves as its trace the fact that this power is
measurable and indeed measured" (p. 70).

The mathematics behind "errant" is named elsewhere in the book, never as forcing. Book V's
introduction calls it "a law of being (theorems of Gödel and Cohen) that the parts of a multiple enjoy
an unassignable or errant excess over its elements" (p. 357). The Notes recall that Gödel (1940)
showed the power of an infinite set can be the next cardinal, and that Cohen (1963) showed "it is
equally coherent with the axioms of set theory for the set of the parts of an infinite set to have a
more or less arbitrary cardinality, in any case one that is as large as one wants. The excess of
parts over elements is ultimately without measure" (p. 549). The dictionary says that "the set of the
consequences of the evental trace" is "a generic set in the sense given to this word by the
mathematician Paul Cohen" (p. 586). The word "forcing" occurs in Logics of Worlds only in its
everyday sense.

### 1.2 Resurrection (pp. 62 to 67, 76)

Production, denial and occultation are three destinations of a truth's present. Resurrection is a
fourth: "a resurrection presupposes a new world, which generates the context for a new event, a new
trace, a new body—in short, a truth-procedure under whose rule the occulted fragment places itself
after having been extracted from its occultation" (p. 65). The subject "travels from world to world
through the centuries. Ancient Spartacus, black Spartacus, red Spartacus" (p. 65). Archimedes's
writings "became unreadable, in a very precise sense: they were in discord with all the subjective
formalisms" until Galileo, Pascal and Fermat reactivated them (p. 66). From this Badiou draws a
principle, and a definition:

> "every truth is eternal; of no truth can it be said, under the pretext that its historical world has
> disintegrated, that it is lost forever. That which suspends the consequences of a truth cannot
> simply amount to a change in the rules of appearing. An act is needed, of denial or occultation"
> (p. 66);
>
> "every faithful subject can also reincorporate into the evental present the fragment of truth whose
> bygone present had sunk under the bar of occultation. It is this reincorporation that we call
> resurrection" (p. 66).

The whole schema "is thus a circulation of the present, which is to say an empirical historicization
of the eternity of truths" (p. 67). In politics, resurrection "brings to light the egalitarian
invariants of every sequence" (p. 76). Underneath, a truth "abides in the multiform materiality in
which it is constructed as the generic part of a world" (p. 63).

The book has no definition of what it is for a truth to "travel from world to world", and no map
between worlds. Books II to VII treat one world at a time.

## 2. Three choices that are mine, not Badiou's

Neither passage can be checked without a model, and the model needs three decisions. They are
flagged here because every verdict below depends on them.

1. **`⇒` is read as the forcing relation.** The formula `ε ⇒ φ` uses the dependence of Book II
   (`p ⇒ q = Σ{t | p ∩ t ≤ q}`, p. 171). Badiou never says that it is forcing. I take the conditions of a
   forcing poset, ordered by "says more" (Badiou: the condition `π₂` "dominates" `π₁`, p. 364), and the
   lower sets of that preorder as the transcendental; `ε ⇒ φ` is then Kripke–Joyal implication, which
   is Kunen's weak forcing as the library defines it. (The correspondence between forcing and
   Heyting-valued, Kripke–Joyal and sheaf semantics is classical, Scott–Solovay and Fourman–Scott. What
   is new here is only that the library's own concrete relation has it on the nose.)
2. **The trace is a condition, with existence `↓ε`.** The trace `ε` exists at exactly the conditions
   that extend it. This is compatible with Book V's picture (`Eε = µ` before the event, `M` after) at
   the generic point: the point affirms `Eε` exactly when `ε` is in the generic part.
3. **A change of world is a frame homomorphism `g : T₂ → T₁`.** It reads each degree of the new
   transcendental as a degree of the old one, and carries every old point `x` to the new point
   `x ∘ g`. This is the weakest notion that gives "the same truth in another world" any content, and
   it is functorial. Badiou's text supplies no such map.

## 3. The world of conditions, in plain terms

A forcing poset is a set of "pieces of information" about a generic object, ordered by strength.
Its lower sets (sets of conditions closed under weakening) form a complete Heyting algebra, so a
transcendental in the sense of Book II: the **world of conditions**. A statement gets as its degree
the set of conditions that force it. Then:

* implication is dependence (`value_imp`), negation is the reverse (`value_not`), the absurd is `µ`,
  and "for all" is the meet of the instances over the names (`value_all`);
* an equation between two names takes a value that is symmetric and transitive, and every name
  exists to the maximal degree (`nameEq_self`), so the names form an object of the world in the sense
  of Book II (`namesAppearing`, an `Appearing`) with no proper inexistent. That is why the clause of
  p. 181 ("for all" as a plain meet with no existence guard), which fails in general (Finding 40),
  is harmless here;
* a point of this transcendental (Book VI, p. 439) is a filter of conditions (`filterPoint`); a
  *generic* filter is a point that decides every sentence exactly as the generic extension does
  (`filterPoint_value`, the truth lemma of Meditation 36);
* every value of a statement is a *regular* degree (`value_isRegular`), because forcing is dense.
  So statements live in the classical transcendental of regular degrees, the Cohen algebra of
  `BookVI/Atonic.lean`; the generic point lives in the intuitionistic world of conditions.

## 4. What Lean checks

### 4.1 `PoliticalTrace.lean`

1. **`⇒` is forcing** (`trace_imp_eq_top_iff`): `(↓ε ⇨ value φ) = M ↔ ε ⊩ φ`. After the event, if the
   trace `ε` lies in the generic part and `ε ⇒ φ` is maximal, `φ` holds in the extension
   (`veridical_of_trace`). With Book V's trace, `ε ⇒ X` is vacuously `M` before the event
   (`trace_imp_before`) and is worth exactly `X` after it (`trace_imp_after`).
2. **Errancy is a value strictly between `µ` and `M`** (`errant_iff`): exactly when some condition
   forces the statement and some condition forces its negation. This is Badiou's "aleatory" third
   case of Meditation 36 (p. 414, in the corrected form of `Subject.forceable_not_forced_iff`).
3. **In Cohen's world the measure is fixed from the empty condition.** `cohen_value_not_CH`: the value
   of "the continuum hypothesis fails" is `M`; `cohen_value_CH`: the value of CH is `µ`
   (`cohenAt_value_not_CH` for Cohen's conditions over any cardinal above `ω₁`). So
   `cohen_trace_fixes_measure`: `ε ⇒ ¬CH` holds for *every* condition `ε`, even `∅`, and
   `cohen_point_fixes_measure`: every generic point affirms it.
4. **Errancy lives between choices of conditions** (`forcing_notions_differ`): there is a countable
   situation satisfying CH (the constructible universe of a countable model) over which Cohen's
   conditions force `¬CH` from the empty condition.
5. **Errant is not lawless** (`state_exceeds`, `finite_measure`, `measure_cofinality`,
   `measure_ne_aleph_omega`): the state of a presentation `A` always exceeds it (Cantor); for finite `A`
   the measure is `2ⁿ` in every situation, so there is nothing to fix; for infinite `A` the measure has
   cofinality above `#A` (König), so for countable `A` it is never `ℵ_ω` (nor any cardinal of
   countable cofinality).
6. **A trace alone is never a truth** (`principal_filter_not_generic`): under Badiou's principle of
   choice (every condition has two incompatible extensions, p. 365), the filter generated by one
   condition misses the dense set of conditions strictly stronger than it or incompatible with it, so
   it is not generic.
7. **The classical shadow is atonic** (`split_of_choice`, `regular_world_atonic`,
   `generic_point_not_a_statement_point`): under the principle of choice the classical world of
   regular degrees has no point at all (Book VI, p. 444), while the world of conditions has the
   generic point. A truth is a point of the world of information, never of the world of statements.

### 4.2 `Resurrection.lean`

1. **Carrying** (`carry`, `carry_id`, `carry_comp`): along every translation every point goes to a
   point, and carrying composes. In this sense "every truth is eternal" and "a circulation of the
   present" are both true, and cheap.
2. **The criterion** (`resurrects_iff_coatom`, via `treatable_iff_coatom`): the old point is
   *resurrected* (its image is treatable by a body of the new world) iff the non-maximal new degrees it
   affirms have a largest element, a degree just below the maximum. It is a condition on the new
   transcendental and the translation only.
3. **The new event makes no difference** (`reincorporates_iff`, `reincorporates_indep`): two events over
   one transcendental reincorporate exactly the same old fragments, whatever their sites, traces and
   bodies.
4. **Where nothing comes back** (`no_resurrection_of_truthless`, `no_resurrection_of_three_coatoms`,
   `no_resurrection_of_no_coatom`): a world that admits no truth resurrects nothing.
5. **The counterexample to p. 66** (`twoPlace_treatable`, `no_resurrection_into_three_places`): the
   two-place world `Opens Bool` has a treatable point (the place `true`). Along the translation induced
   by the inclusion of the two places into a three-place discrete world, it becomes the place `0`, and
   no body of that world can treat it, because that world has three coatoms. The same holds in any
   `T₁` space with three places or more, the real line included (`t1_no_truth`).
6. **The cycle** (`occultation_and_return`, `occultation_and_return_treats`): the same point is
   treatable in the old world, untreatable in the three-place world, and treatable again in a later
   two-place world, as a point and as a body (`canonical_treats_iff`).
7. **Naming** (`generic_not_named`): under the principle of choice a generic part is never an element
   of the situation it is generic for: its complement would be a dense set that it misses. This is the
   model-theoretic counterpart of `IsGeneric.notMem` (p. 372) for models of ZFC.

## 5. Claim by claim

| # | Badiou says | Page | Verdict | Lean and why |
|---|---|---|---|---|
| P1 | the power of the state over a presentation exceeds it ("superpower") | 70, 72 | Confirmed | `state_exceeds` (Cantor), for every `A` |
| P2 | that power is "errant or without measure" | 69, 70, 357, 549 | Confirmed with two provisos | `A` must be infinite (`finite_measure`: the measure is `2ⁿ`); "without measure" means unbounded and undecided, not arbitrary: no cardinal of countable cofinality is possible for countable `A` (`measure_ne_aleph_omega`); no upper bound exists (`cohenAt_value_not_CH`, `errancy_of_excess_any`) |
| P3 | the event fixes the measure: `ε ⇒ {St (A) = α}` | 72 | Reading, and imprecise about what fixes | `⇒` is forcing (`trace_imp_eq_top_iff`). But in Cohen's world every trace, even `∅`, forces `¬CH`, and `CH` has value `µ`: the trace selects nothing, the choice of conditions does (`cohen_trace_fixes_measure`, `forcing_notions_differ`). A statement is errant in a world only if both it and its negation are forceable (`errant_iff`) |
| P4 | Spartacus "leaves as its trace the fact that this power is measurable and indeed measured" | 70 | Illustration; no further content | after the event the measure statement holds in the extension (`veridical_of_trace`, `trace_imp_after`) |
| P5 | "the set of the consequences of the evental trace" is "a generic set" | 586 | Needs a reading | one trace is never generic (`principal_filter_not_generic`); the generic part is the whole procedure extending it, and is never named in the situation (`generic_not_named`) |
| R1 | "every truth is eternal ... lost forever" | 66 | Confirmed, in a weak sense | `carry`, `carry_comp`: every point goes along every translation |
| R2 | a resurrection needs a new world, "a new event, a new trace, a new body" | 65 | Confirmed as necessary; irrelevant to what returns | `reincorporates_indep` |
| R3 | what "suspends the consequences of a truth cannot simply amount to a change in the rules of appearing. An act is needed" | 66 | **Fails** when "change in the rules" is a change of transcendental and "consequences" is the present | `no_resurrection_into_three_places`, `occultation_and_return`: the logic alone empties the present |
| R4 | "every faithful subject can also reincorporate ..." | 66 | True exactly when the receiving world allows it | `resurrects_iff_coatom`; false into any world with no truth (`no_resurrection_of_truthless`) |
| R5 | "a circulation of the present" | 67 | Confirmed as functoriality; the cycle is realized | `carry_comp`, `occultation_and_return_treats` |
| R6 | a truth "is constructed as the generic part of a world" | 63 | Observation | `generic_not_named`: a generic part is not named in its situation |
| R7 | resurrection "brings to light the egalitarian invariants of every sequence" | 76 | No formal content in this model | "invariant" needs a structure on the family of worlds that the book does not give |

## 6. What it means

**One logic, not two.** The Heyting algebra of Logics of Worlds and the forcing relation of Being and
Event are the same structure seen from two sides. A degree of the transcendental is a set of conditions
closed under weakening, dependence is forcing implication, "for all" is a meet over names, the names are
an object of the world with no inexistent, and points are filters. Once the trace is read as a
condition, Book I's formula `ε ⇒ {St (A) = α}` has exactly one meaning. A further piece of structure
is new for the project: every statement takes a *regular* degree, so the statements of the situation
live in a classical world (the Cohen algebra, Book VI's explicit atonic world) that has no points,
while the world of conditions has points, among them the generic ones. Book VI's two themes, points and
atonic worlds, and Being and Event's two themes, the generic and the situation, are therefore one
distinction: a truth is a point of the information, never of the statements. This also explains why
Badiou can say both that a truth is "constructed as the generic part of a world" (p. 63) and that it
is indiscernible from inside the world.

**Who fixes the measure?** On p. 72 the *event* fixes the errant power. In Cohen's own conditions the
empty condition already forces the negation of CH, so no trace, and no generic part, selects anything.
The measure is fixed by the choice of conditions (the forcing notion), before any truth is produced. Over
one situation there are several choices (`forcing_notions_differ`), and errancy is between them. Inside
one world a statement is errant only if conditions on both sides can be reached, which is the aleatory
case. By the standard homogeneity of Cohen's poset (not formalized here), no sentence about the ground
situation with ground parameters is errant in a Cohen world at all: the errancy there belongs to
statements about the generic itself. To make a *trace* decide a measure one needs a different poset, for
instance a sum of incompatible branches, each forcing its own value; that is a legitimate site for a
political event, but it is not Cohen's. So Badiou's sentence is true of a suitably chosen site and
imprecise as a reading of Meditation 36: what "fixes" the measure is the site's design, and the
event's trace only says in which branch we are.

**Errant, but not lawless.** "Without measure" (pp. 69, 70, 549) is unbounded and undecided, not
arbitrary. The state of an infinite presentation is strictly bigger (Cantor), has cofinality above the
presentation (König), and for a finite presentation is simply `2ⁿ`. The text's "more or less arbitrary
cardinality" (p. 549) is right only with the "more or less".

**A trace is not a truth.** Badiou calls the consequences of the trace generic (p. 586). One condition
never is: its filter is not generic under the principle of choice. What is generic is the whole
procedure, an infinite descent that contains the trace and is never named in the situation. In
the political example this reads well: the date of the rising (the trace) is one fact; the truth is
the open-ended sequence it initiates, which no state predicate can name.

**Resurrection depends on the receiving logic.** The model splits p. 66 into two claims. (E) The truth
survives every change: true, and cheap, since a point can always be carried (`carry`). (S) Only an act of
denial or occultation can suspend its consequences: false in the model. A change of transcendental
alone can make every body unable to hold the point, as when a two-pole world (a decision, yes or no) is
replaced by a three-pole one, because a three-pole world has no truths at all. The same point returns
when the logic returns to two poles (`occultation_and_return`). The Archimedes story, rewritten this
way, needs no scholastic act to explain why his writings were unreadable for centuries, only a world
whose logic admits no truth; and the Renaissance world is one that admits it again. Badiou's insistence
on an *act* may be an ethical thesis (somebody is responsible for occultation), and the model cannot
test it, since acts are not represented in it. What the model does show is that acts are not needed to
explain the suspension. It also gives p. 66's reincorporation an exact criterion
(`resurrects_iff_coatom`) and shows that a new event, trace and body, which the text stresses, do not
change what returns.

**Naming and occultation.** The obscure subject, which does the occulting, invokes "a full and pure
transcendent Body, an ahistorical or anti-evental body (City, God, Race...)" (pp. 59 to 60): a totality
that the situation can name. A generic part is never named by the situation (`generic_not_named`). The
two pull in opposite directions: a Body that names everything leaves no room for a generic part, and a
generic part is exactly what no name of the situation reaches. This is an interpretive remark, not a
theorem about occultation.

## 7. Limits and what is not done

* The reading in section 2 is mine. If "change in the rules of appearing" means a change inside one
  transcendental, the model has nothing to say: for a fixed transcendental the present never changes.
* The atonic results are conditional on Badiou's principle of choice (every condition has two
  incompatible extensions, p. 365). For the Cohen poset of the vendored library that is a routine
  check, not carried out: the library only states what it needs. The same holds for "no ground-parameter
  sentence is errant in a Cohen world", which rests on the standard weak homogeneity of `Add(ω, δ)`.
* The exact value `|𝒫(ω)| = ℵ₂` in the Cohen extension (nice-name counting) and forcing the continuum
  hypothesis (σ-closed `Add(ω₁, 1)`) are not in the library, so no single world with an errant CH has
  been built. A lottery sum of two posets would give one.
* Acts (denial, occultation) have no semantic counterpart here; `BookI/Matheme.lean` has their
  syntax only.
* Translations between worlds are my modeling choice; the book gives none.
* Not started: Veilahti's split of the postulate (paper §19.1 item 4).
