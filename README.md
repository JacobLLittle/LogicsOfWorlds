# Logics of Worlds in Lean

A Lean 4 + Mathlib formalization of the mathematical core of Alain Badiou's
*Logics of Worlds* (Being and Event II), starting with the Greater Logic
(Books II and III).

The aim is to check Badiou's own statements and proofs as he writes them,
and to test published critiques (Veilahti, "Alain Badiou's Mistake",
arXiv:1301.1203) mechanically.

## Layout

| File | Covers |
|------|--------|
| `LogicsOfWorlds/Transcendental.lean` | Book II §3, the transcendental as a frame (complete Heyting algebra) |
| `LogicsOfWorlds/Object.lean` | Book III §3, atomic logic: appearing, existence, atoms, postulate of materialism, P.1–P.7 |
| `LogicsOfWorlds/Functor.lean` | Scholium: the transcendental functor, complete form of the onto-logy of worlds, counterexample |
| `LogicsOfWorlds/Sheaf.lean` | Repair of the scholium: atoms form a sheaf on T; the postulate = every section comes from an element |
| `LogicsOfWorlds/Relation.lean` | Book IV relations, P.8–P.10, the inexistent, universal exposure (second thesis of materialism) |
| `LogicsOfWorlds/Worlds.lean` | Book IV ontology of worlds; counterexample to "inaccessible closure" |
| `LogicsOfWorlds/Topos.lean` | "A world is a Grothendieck topos": his category has no initial object |
| `LogicsOfWorlds/Strict.lean` | The literal (unique-element) reading of the postulate, and which findings it removes |
| `LogicsOfWorlds/BookV/Site.lean` | Book V ontology of the site: no `A ∈ A` in ZF |
| `LogicsOfWorlds/BookV/Change.lean` | Book V logic of change: consequence, real affection, fact, singularity, the table of the forms of change |
| `LogicsOfWorlds/BookV/Event.lean` | Book V event as a passage between two indexings; destruction theorem and counterexamples |
| `LogicsOfWorlds/BookV/Graded.lean` | Book V follow-up: partial sublation, degree of sublation, materialist example |
| `LogicsOfWorlds/BookV/Recast.lean` | Book V follow-up: events that change the transcendental; points and pure recastings |
| `LogicsOfWorlds/BookVI/Points.lean` | Book VI points, positivations, interior, atonic and tensed worlds |
| `LogicsOfWorlds/BookVI/Tensed.lean` | Book VI: every infinite complete chain is tensed |
| `LogicsOfWorlds/BookVI/Atonic.lean` | Book VI: an explicit atonic classical world (regular degrees of the binary tree) |
| `LogicsOfWorlds/BookVI/Spatial.lean` | Book VI: when points summarize a world (enough points); classical point spaces are discrete |
| `LogicsOfWorlds/Inaccessible.lean` | Statement 40 is false on Badiou's own definition of "inaccessible": a closed world `H` with ℶ_ω < \|H\| ≤ 2^ℶ_ω |
| `LogicsOfWorlds/Audit.lean` | Fidelity audit: Badiou's own "inaccessible", formula 8 inside an event, the Kronecker note |
| `LogicsOfWorlds/BookVI/Bodies.lean` | Book VI points plugged into Book VII bodies; no body treats a point in an atonic world |
| `LogicsOfWorlds/Repair.lean` | Repaired topos claim: up to atoms, objects embed fully and faithfully into sheaves on T |
| `LogicsOfWorlds/Body.lean` | Book VII bodies and organs; formula 8 and organ counterexamples; repaired organ |
| `LogicsOfWorlds/Completion.lean` | Every sheaf on T comes from a materialist object (Fourman–Scott completion) |
| `LogicsOfWorlds/FrameSite.lean` | The transcendental as a site: territories are the canonical Grothendieck topology on T |
| `LogicsOfWorlds/WorldTopos.lean` | "A world is a Grothendieck topos": `World T ≌ Sheaf(T)`; the literal category is a topos under the strict postulate, not under the existence reading |
| `LogicsOfWorlds/IndexedTopos.lean` | Badiou's note on p. 548: sets indexed with and without the postulate form the same topos; the Kronecker tactic as an isomorphism |
| `LogicsOfWorlds/ToposPoints.lean` | Book VI points are the points of the topos (fiber functors on the site of territories); enough points; atonic worlds are toposes without points |
| `LogicsOfWorlds/TruthValues.lean` | The object of truth values (subobject classifier) of a world is its transcendental: `Ω(p) = {q ≤ p}`; global truth values = `T`; "and" = conjunction; identity of truth values = mutual dependence |
| `LogicsOfWorlds/WorldLogic.lean` | The connectives of a world are Badiou's operations: subobjects ordered like truth maps; "or" = union, "implies" = dependence, "not" = reverse; classical worlds = Boolean toposes |
| `LogicsOfWorlds/WorldQuantifiers.lean` | The quantifiers of a world: ∃ and ∀ as adjoints of substitution; ∃ = Badiou's envelope `Σ_a P(a)`; ∀ = `Π_a (Ea ⇒ P(a))`; his counter-envelope is `µ` at the inexistent; properties of an object = identity-respecting degrees `≤ Ea` |
| `LogicsOfWorlds/WorldFormulas.lean` | First-order formulas in a world: meaning in the topos (subobjects of `A^n`) = Kripke–Joyal forcing = Badiou's operations with existence written in; `(∀x)(∃y)(∀z)ℜ` evaluated (p. 182); the literal clauses invert "everything exists" and "something does not exist" |
| `LogicsOfWorlds/WorldEquality.lean` | Equality in a world: the diagonal's truth value at `(a, b)` is Badiou's `Id(a, b)`; `a = a` is `Ea`; Leibniz's law, graded, for every formula; the law of identity is `M` in the topos and `µ` on the literal clauses; subobjects of `1` = `T` as orders |
| `LogicsOfWorlds/WorldSorts.lean` | Formulas over several objects (many-sorted): products of different objects, meaning in the topos = forcing = Badiou's operations with existence written in, each quantifier over its own object; relation symbols applied to any variables of the right sorts |
| `LogicsOfWorlds/WorldRelations.lean` | Badiou's relations between objects (p. 337) are exactly the functional relations of the world's logic: graphs are total and functional; conversely every total functional predicate is a relation when `B` obeys the postulate (needed: counterexample); relations up to atoms = total functional subobjects of `A × B`, also in the topos |
| `LogicsOfWorlds/Exposure.lean` | Universal exposure (pp. 340–352) is trivial: the source of a relation is a universal exponent and every universal exponent, Badiou's graph included, is isomorphic to it, so every world is logically complete whatever its size; worlds also have all limits. Set-theoretic half: for every uncountable strong limit `κ` (Badiou's "inaccessible" and the standard one) a closed world of size `κ` lacks `A × B` and the graph of a relation (Lemmas 1–2 fail); products exist iff the world is closed under pairs; Badiou's pair `{a, {a, b}}` is injective |
| `LogicsOfWorlds/WorldProtocol.lean` | Badiou's protocol of evaluation needs no postulate of materialism: for every object the value of a formula at a tuple of elements is computed by his operations with existence written in; the postulate only makes every section an element |
| `LogicsOfWorlds/WorldTranslation.lean` | What travels from world to world: an object read along a frame homomorphism `g : T₂ → T₁`; geometric statements (and, or, there exists) keep their value, positive ones (also for all, and implies or not with a geometric hypothesis) keep at least their value, dependences and absolutely true positive sentences are carried; exactly the complete Heyting homomorphisms (open maps of locales) keep the whole logic, and every frame homomorphism out of a Boolean transcendental is one |
| `LogicsOfWorlds/WorldTranslationExamples.lean` | What does not travel: a three-valued chain read in a classical world loses "not" and "not not", an infinite chain read in the two-valued world loses an infinite "for all" |
| `LogicsOfWorlds/BookI/Matheme.lean` | Book I mathemes as a formal language: the three figures, unconscious, bars, destinations |
| `LogicsOfWorlds/BookI/Semantics.lean` | Book I in the Greater Logic: trace, body, present as predicate, negation of the trace |
| `LogicsOfWorlds/BookI/Present.lean` | The present as treated points; treatment depends only on the transcendental |
| `LogicsOfWorlds/BookI/Traces.lean` | Traces of the truth procedures (art, science, love) |
| `LogicsOfWorlds/BookI/Conditions.lean` | The five conditions for a truth (p. 490), independence, p. 491, "What is it to live?" |
| `LogicsOfWorlds/BookI/TruthWorlds.lean` | Which worlds admit a truth: a point is treatable iff its non-maximal affirmations lie under one affirmed coatom; no truth without a coatom or with three coatoms; a finite world admits a truth iff it has an intermediate degree and at most two coatoms; a T₁ space's topology admits one iff the space has exactly two points; the grid `Fin 3 × Fin 3` admits one |
| `LogicsOfWorlds/BookI/TruthClassification.lean` | The complete classification of worlds that admit a truth: Book VI points are exactly the prime degrees; a world admits a truth iff its maximum is isolated over a world with a point, or two coatoms cover everything below the maximum; three degrees that pairwise join to the maximum forbid every truth; a product of two worlds admits one iff both have an isolated maximum, three non-trivial factors never; a new maximum added on top keeps a truth iff the old world has a point; `2 × 2 × B` (atomless `B`) and the atonic world with a new maximum show both side conditions of the old exact answer are needed |
| `LogicsOfWorlds/BookI/PoliticalTrace.lean` | The political trace (pp. 69–72) read with forcing: the conditions of a forcing poset as a transcendental, `⇒` is the forcing relation, points are filters and generic points are extensions, errancy, Cohen's measure fixed from the empty condition, Cantor and König, the atonic shadow |
| `LogicsOfWorlds/BookI/Resurrection.lean` | Resurrection (pp. 62–67): carrying points along changes of world, the criterion, a two-place world whose truth no three-place world can hold (p. 66 fails), the occultation cycle, generic parts are not named |
| `LogicsOfWorlds/BookI/PostulateSplit.lean` | The postulate split in two (existence, uniqueness) and what Book I needs of each: treated iff treatable and the trace is not cloned, treatable alone when "other than `ε`" is read up to atoms, clones as fake bodies, doubling is an isomorphism of worlds that empties the present, without existence the body matters, the negative results need only restriction of the trace; Veilahti's two halves hold automatically in the format |
| `LogicsOfWorlds/BookI/TranslationPoints.lean` | A truth carried to a new world decides the geometric statements about its objects as the old truth decides their translations (the stalk lemma); in the two-place into three-place example the invariants travel and no body there treats the truth |
| `BeingAndEvent/Void.lean` | *Being and Event* Med. 3–5: the void, separation, no set of all sets |
| `BeingAndEvent/Excess.lean` | Med. 7–8, 26: belonging/inclusion, point of excess, Cantor, König, Easton's constraints |
| `BeingAndEvent/Nature.lean` | Med. 11–15: natural multiples are ordinals; "Nature does not exist"; limit ordinals |
| `BeingAndEvent/Infinity.lean` | Med. 13–15: infinity as a second existential decision (hereditarily finite sets) |
| `BeingAndEvent/Site.lean` | Med. 16–18: evental sites, historical situations, foundation, the forbidden event |
| `BeingAndEvent/Generic.lean` | Med. 33–34: conditions, dominations, generic parts, indiscernibility, existence |
| `BeingAndEvent/Series.lean` | Med. 33: Badiou's 0/1 series, his examples of dominations, Cohen's new real |
| `BeingAndEvent/Names.lean` | Med. 34: names, referents, canonical names, the name of the indiscernible |
| `BeingAndEvent/RankZero.lean` | App. 7: forcing of equality for names of rank 0; the printed definition against the one the proof uses |
| `BeingAndEvent/Extension.lean` | App. 8: the generic extension is denumerable, transitive, closed under union; the separation step |
| `BeingAndEvent/CohenConditions.lean` | App. 9–12: Cohen's triplet conditions, distinct generic parts, the collapse, antichains, maintenance of cardinals |
| `BeingAndEvent/Subject.lean` | Med. 35–36: the fundamental law of the subject, the three cases, consistency, Cohen for every cardinal `δ > ω₁` with the cardinals of the extension, and the independence of CH |
| `BeingAndEvent/Ordinals.lean` | Med. 34 §6: the generic extension adds no ordinal (the rank bound for arbitrary names that Badiou's proof lacks) |
| `BeingAndEvent/Constructible.lean` | Med. 29: `L₁ = {∅}`, a set first appears at a successor level (p. 299), foundation from the levels (p. 304), the inequality printed on p. 308 contradicts Cantor, `Con(ZFC) → Con(ZFC + V = L)` |
| `BeingAndEvent/ConstructibleReals.lean` | Med. 29 §3 (p. 303): `L` computes pairs, unions, functions, ordinals, `ω` correctly; cardinals of the universe stay cardinals of `L`; if every real is constructible then CH, so Meditation 36's extension has a non-constructible real |
| `ZFCForcing/` | Vendored forcing library (Xiang's `zfc-forcing-lean`, Apache 2.0): countable models of ZFC, forcing, truth lemma, Cohen `Add(ω, δ)` (parametrized by `δ` here), `L`; see its README |
| `paper/notes/being-and-event.md` | *Being and Event* write-up for the paper |
| `paper/notes/forcing.md` | Write-up: forcing and the subject, Meditations 35–36 and Appendices 7–12 of *Being and Event* |
| `paper/notes/forcing-ordinals.md` | Write-up: the generic extension adds no ordinal (Meditation 34 §6), and the gap in the proof |
| `paper/notes/forcing-cohen-any-cardinal.md` | Write-up: Cohen's theorem for every cardinal, the cardinals of the extension, and two slips in Meditation 36's summary |
| `paper/notes/constructible.md` | Write-up: the constructible universe (Meditations 27–29, Appendix 4) claim by claim; "the classic sets of active mathematics are all constructible" (p. 303) is not a theorem |
| `paper/notes/book1-subject.md` | Book I write-up for the paper |
| `paper/notes/book1-resurrection-and-political-trace.md` | Write-up: resurrection and the political trace of Book I, read with forcing; `⇒` is forcing, the choice of conditions fixes the measure, and a change of logic alone suspends a truth |
| `paper/notes/topos.md` | Topos write-up for the paper: the four readings of p. 295 |
| `paper/notes/topos-points.md` | Write-up: Badiou's points are the points of the topos |
| `paper/notes/truth-values.md` | Write-up: the world's object of truth values is its transcendental (p. 173) |
| `paper/notes/world-logic.md` | Write-up: the world's connectives are Badiou's transcendental operations (p. 175) |
| `paper/notes/quantifiers.md` | Write-up: the quantifiers of a world; "there exists" checks out (p. 179), "for all" needs existence (p. 181) |
| `paper/notes/formulas.md` | Write-up: formulas with relations and nested quantifiers; "it can be done" (p. 182) checks out; the world's logic cannot say that there is an inexistent (pp. 208, 343) |
| `paper/notes/equality.md` | Write-up: equality in a world; `Id` is the truth value of `x = y` (pp. 243, 259); existence as self-identity; the gloss on the inexistent (p. 247) |
| `paper/notes/world-translations.md` | Write-up: what travels from world to world; the protocol needs no postulate, geometric statements travel along every translation, denials and infinite universals do not, open maps keep everything, and the invariants travel while the present need not (pp. 66, 76, 520–521) |
| `paper/paper.md` | Write-up: Badiou's text, quotes, and what the formalization found |
| `ROADMAP.md` | Milestones and findings so far |

Every definition cites the page of the English translation (Continuum, 2009)
it comes from. Places where the translation needed a judgment call are marked
**NOTE** in the source.

## Building

```sh
lake build
```

The Mathlib binary cache (`lake exe cache get`) is optional; without it
`lake build` compiles only the Mathlib modules this project imports.

A file that compiles with no `sorry` is a machine-checked proof. To audit
which axioms a theorem relies on:

```lean
#print axioms LogicsOfWorlds.Appearing.P7
```
