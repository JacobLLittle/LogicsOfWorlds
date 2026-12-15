# Roadmap

## Milestone 1: T-sets (done)
- [x] Transcendental = `Order.Frame` (Book II §3)
- [x] Function of appearing, Ax. Id.1–2; existence `E`; P.1
- [x] Atoms (Ax. α.1–2), real atoms, postulate of materialism; P.2

## Milestone 2: Atomic logic (done)
- [x] Localization `a ⌠ p` is an atom; under the postulate it is real
- [x] Compatibility and P.3 (both directions, incl. Appendix 1)
- [x] Order `<`, P.4, P.5, the localization characterization (Appendix 2)

## Milestone 3: Real synthesis (done)
- [x] P.6, lemma Ψ, lemma e(Ψ), P.7 (fundamental theorem of atomic logic)

## Milestone 4: The transcendental functor (Scholium, pp. 277–296) (done)
- [x] `F_A(p) = {x | Ex = p}`, lemmas D and B, restriction
- [x] Coherence `‡` = sheaf matching condition
- [x] Complete form of the onto-logy of worlds: existence, envelope, uniqueness up to atoms
- [x] Counterexample: literal uniqueness ("only one element ε") is false

## Milestone 5: The sheaf, done properly (done)
- [x] Atoms of extent p form a presheaf; sheaf condition with unique gluing; no postulate needed
- [x] Postulate ⇔ every section comes from an element
- [x] Restate with Mathlib `CategoryTheory.Sites` (functor `Tᵒᵖ ⥤ Type`, canonical topology); territories are exactly the canonical topology (`FrameSite.lean`)

## Milestone 6: Book IV (done)
- [x] Ontology of worlds: elements smaller than the world, worlds infinite, `V_(ω+ω)` counterexample to inaccessibility
- [x] Relations, P.8–P.10, proper inexistent, universal exposure (second thesis of materialism)
- [x] "A world is a Grothendieck topos": false as defined, no initial object (`Topos.lean`)
- [x] Strict reading of the postulate removes Findings 1, 9, 11 but contradicts p. 251 (`Strict.lean`)

## Milestone 7: Book V, the four forms of change (done)
- [x] Site: `A ∈ A` impossible in ZF (`ZFSet`), site modelled by a designated element
- [x] Consequence, real affection, modification, fact, singularity, strong singularity
- [x] Every line of the Table of the forms of change (p. 395); no strong singularity in one indexing
- [x] Event as a passage between two indexings: absolutization of the inexistent, destruction theorem
- [x] Counterexamples: an event with no death; an event where only the site dies
- [x] Destruction holds under the strict postulate; the swap survives it
- [x] Partial sublation (facts raising the inexistent to degree p) as a graded notion (`BookV/Graded.lean`)
- [x] Events that change the transcendental itself, not only the indexing (`BookV/Recast.lean`)
## Milestone 8: The repaired topos claim (done)
- [x] Relations induce morphisms of atom sheaves; full and faithful up to atoms; functorial (`Repair.lean`)
- [x] One-point inexistent object is initial up to atoms
- [x] Essential surjectivity: every sheaf on T comes from an object, and that object satisfies the postulate (`Completion.lean`)
- [x] Package as a Mathlib `CategoryTheory.Equivalence` with `Sheaf` on the canonical topology (`WorldTopos.lean`: `World.equivSheaf`, `world_isGrothendieckTopos`)
- [x] Badiou's category exactly as defined: a topos under the strict postulate, not under the existence reading (`StrictWorld.isGrothendieckTopos`, `LitWorld.not_isGrothendieckTopos`)
- [x] Initial object and subobject classifier of a world; the "category of all the sheaves" of p. 295 is all of `Sh(T)` (`atomSheaves_isGrothendieckTopos`)
- [x] Badiou's note on p. 548: sets indexed with and without the postulate form the same topos; the Kronecker tactic is an isomorphism there (`IndexedTopos.lean`)

## Milestone 9: Book VII (bodies) (done)
- [x] Incorporation, body, compatibility, ε as envelope (formulas 1–7)
- [x] Efficacious part, organ immanent to its part
- [x] Counterexamples: formula 8 false; organ depends on choice of envelope
- [x] Repaired, well-defined notion of "treats a point"
- [x] Connect to Book VI's actual points (`BookVI/Bodies.lean`: points are point-like; no treatment in atonic worlds)

## Milestone 9: Book V follow-ups and Book VI, points (done)
- [x] Partial sublation: degree of sublation; a materialist fact that raises the inexistent to its own degree
- [x] Recasting the transcendental: pure recasting is never an event; a point turns a fact into a singularity
- [x] Points = frame homs to Prop; Ex. 1–2, Lemma 1; positivations; Int satisfies A-int1–4 and is the interior of the point topology
- [x] Atonic theorem (Lemmas 2–4) and its converse; points ≃ isolates in classical worlds
- [x] Tensed worlds: none finite or classical; every infinite complete chain is tensed
- [x] An explicit atonic classical world: regular degrees of the binary tree (`BookVI/Atonic.lean`); classicization kills the tree's points
- [x] Enough points: atonic worlds never; chains and the tree do; a classical world does iff atomic, and then it is `P(points)` with discrete point space (`BookVI/Spatial.lean`)

## Milestone 10: Book I, the formal theory of the subject (done)
- [x] Mathemes as a formal language: faithful, reactive, obscure, Furet (`BookI/Matheme.lean`)
- [x] Dominant instance / unconscious, double bar, destinations, production → denial → occultation
- [x] Greater Logic semantics: trace, body, present as predicate; negation of the trace (`BookI/Semantics.lean`)
- [x] Present as the set of treated points; treatment depends only on `T` and the point (`BookI/Present.lean`)
- [x] Traces of art, science and love as passages between indexings (`BookI/Traces.lean`)
- [x] Resurrection: translations of worlds carry points; criterion, the p. 66 counterexample, the occultation cycle (`BookI/Resurrection.lean`)
- [x] Political trace: `⇒` on the world of conditions is the forcing relation; errancy, Cohen, Cantor and König, the atonic shadow (`BookI/PoliticalTrace.lean`)
- [x] Re-test the present under Veilahti's split of the postulate: his two halves hold automatically in Badiou's format; the postulate's own split is existence against uniqueness, and Book I needs uniqueness only at the trace (`BookI/PostulateSplit.lean`)

## Milestone 11: The five conditions for a truth and "What is it to live?" (done)
- [x] Five conditions (p. 490) defined; decreasing generality proved (`BookI/Conditions.lean`)
- [x] Independence: a world failing exactly at each condition
- [x] Under the strict postulate, conditions 3–5 depend only on `T` and the point
- [x] The p. 491 argument and "some truths are always possible" refuted; classical and linear worlds characterized
- [x] Living elements (Conclusion): life depends only on degree of existence under the postulate
- [x] Characterize treatable points for an arbitrary frame: treatable iff the non-maximal affirmations lie under one affirmed coatom; no truth without a coatom or with three; exact answers for finite worlds and for T₁ spaces (`BookI/TruthWorlds.lean`)
- [x] Complete classification of the worlds that admit a truth, for every frame: Book VI points are the prime degrees; a truth exists iff the maximum is isolated over a world with a point, or two coatoms cover everything below it; products of two worlds, three scales, a new maximum on top, and the two infinite examples that show the old side conditions are needed (`BookI/TruthClassification.lean`)

## Milestone 12: Being and Event, the mathematics (done)
- [x] Void unique and universally included; no set of all sets; separation needs a given multiple (`BeingAndEvent/Void.lean`)
- [x] Normal, singular, excrescent; theorem of the point of excess (separation only); Cantor for the state (`Excess.lean`)
- [x] Natural multiples = ordinals; homogeneity, connectedness, minimality; "Nature does not exist" (`Nature.lean`)
- [x] Infinity as a second existential seal: hereditarily finite sets satisfy every constructive Idea, contain no limit ordinal (`Infinity.lean`)
- [x] Evental sites, historical situations, foundation; no sites in nature; the event `e = X ∪ {e}` is forbidden (`Site.lean`)
- [x] Easton constraints: Cantor, monotonicity, König; `2^ℵ₀ ≠ ℵ_ω`; `ℵ_(ω₁)` passes all of them (`Excess.lean`)
- [x] Conditions, correct parts, dominations, generic parts; the generic is not in S; existence for denumerable S (`Generic.lean`)
- [x] Badiou's 0/1 series: every example on p. 371 checked; the generic determines a new real (`Series.lean`)
- [x] Names, referents, canonical names, the name of the indiscernible (`Names.lean`)
- [x] Forcing relation and truth lemma (Meditations 35–36) over a countable model of ZFC (see Milestone 13)
- [x] Cohen: `2^ℵ₀ > ℵ₁` in a generic extension (Meditation 36; see Milestone 13)
- [x] Constructible universe and Gödel's `L` (Meditations 27–29, Appendix 4), every claim checked: the first levels, a set first appears at a successor level, foundation from the levels, `Con(V = L)`, absoluteness of union, ordinals and `ω`, the cardinals of a model stay cardinals of `L`; if every real is constructible then CH, so p. 303 fails in Meditation 36's extension (`BeingAndEvent/Constructible.lean`, `ConstructibleReals.lean`)

## Milestone 13: Being and Event, forcing and the subject (done)
- [x] Vendored a sorry-free Lean 4 forcing library (Xiang's `zfc-forcing-lean`, Apache 2.0): countable models of ZFC, Kunen's forcing, definability and truth lemmas, the generic extension is a model of ZFC, Cohen's `Add(ω, ω₂)` gives `¬CH`, `L ⊨ CH` (`ZFCForcing/`)
- [x] Fundamental law of the subject in both of Badiou's forms; forcing is definable in `S`; negation; the three cases with converses (`BeingAndEvent/Subject.lean`)
- [x] Consistency, "theorem or undecidable", independence of CH; Meditation 35: veracity in `S` can change, the "undecidable" outcome is impossible, nothing disappears, principle of inexistents
- [x] Appendix 7: forcing of equality for names of rank 0; the printed definition against the one the proof uses (`RankZero.lean`)
- [x] Appendix 8: the extension is denumerable, transitive and closed under union; the separation step (`Extension.lean`)
- [x] Appendices 9–12: Cohen's triplet conditions, `δ` distinct generic parts, the collapse, the antichain criterion (repaired by counting), every antichain is denumerable (`CohenConditions.lean`)
- [x] Cohen's theorem for an arbitrary cardinal `δ` of `S`, inside the library (`cohenPosetAt δ`), every cardinal of `S(♀)` comes from `S` and all from `ω₁` on are kept (`Subject.lean`, `ZFCForcing/Cohen/CohenForcing.lean`)
- [x] The ordinals of `S(♀)` are exactly those of `S` (Meditation 34 §6, p. 385; used on pp. 428 and 475): `BeingAndEvent/Ordinals.lean`; Badiou's proof has a gap, the claim is true

## Fidelity audit (`paper/notes/audit.md`, `Audit.lean`)
- [x] Every core definition compared with the text; counterexamples satisfy the full axioms
- [x] "Inaccessible" in Badiou's own sense (strong limit): `V_(ω+ω)` qualifies, Finding 7 reclassified
- [x] Formula 8 counterexample arises from a genuine event with a strict before-state
- [x] p. 295 names the category of sheaves: Finding 11 reclassified; Badiou's Kronecker note (pp. 546–548) checked
- [x] Closed world `H` with ℶ_ω < |H| ≤ 2^ℶ_ω: Statement 40 false on Badiou's own definition (`Inaccessible.lean`), Finding 7 restored with a new witness

## Stretch
- [x] T-sets over a frame ≃ sheaves on the frame (Higgs / Fourman–Scott) (`WorldTopos.lean`)
- [x] Book VI points = points of the topos `Sh(T)`; enough points = Mathlib `HasEnoughPoints`; atonic worlds are toposes without points (`ToposPoints.lean`)
- [x] The subobject classifier of a world is the transcendental as an object, `p ↦ {q | q ≤ p}`; global truth values = `T`; "and" = conjunction; identity of truth values = mutual dependence (`TruthValues.lean`)
- [x] The connectives of a world's topos are Badiou's operations: "or" = union, "implies" = dependence, "not" = reverse; classical worlds = Boolean toposes (`WorldLogic.lean`)
- [x] The quantifiers of a world's topos: "there exists" = Badiou's envelope `Σ_a P(a)`; "for all" = `Π_a (Ea ⇒ P(a))`, not his counter-envelope, which is `µ` at the inexistent; properties = degrees `≤ Ea` that respect identity (`WorldQuantifiers.lean`)
- [x] First-order formulas in a world: their topos meaning is computed by forcing, and for Badiou's objects by his operations with existence written in; `(∀x)(∃y)(∀z)ℜ` evaluated (p. 182); read literally, his clauses invert "everything exists" and "something does not exist" (`WorldFormulas.lean`)
- [x] Equality in a world: the truth value of `a = b` is Badiou's `Id(a, b)`; existence is self-identity and is definable; Leibniz's law holds, graded, for every formula; the subobjects of `1` are `T` as orders (`WorldEquality.lean`)
- [x] Relations between different objects: many-sorted formulas over several objects, computed by forcing and by Badiou's operations (`WorldSorts.lean`); Badiou's relations (p. 337) are exactly the predicates the world's logic counts as total and functional, up to atoms, when the target obeys the postulate (`WorldRelations.lean`)
- [x] Universal exposure and the closure of worlds (pp. 340–352): the source of every relation is a universal exponent, so every world is logically complete whatever its size; for every uncountable strong limit `κ` a closed world of size `κ` lacks products and graphs (Lemmas 1–2), repaired exactly by pairing (`Exposure.lean`)
- [x] Split the postulate and see which proofs break: existence (restriction and gluing) against uniqueness (no clone of the trace); the treated points are exactly the treatable ones with no clone, and exactly the treatable ones when "other than `ε`" is read up to atoms; without existence the body matters; the negative results need only restriction; doubling is an isomorphism of worlds that empties the present (`BookI/PostulateSplit.lean`)
- [x] What travels from world to world: Badiou's protocol of evaluation needs no postulate of materialism (`WorldProtocol.lean`); translating an object along a frame homomorphism keeps geometric statements exactly and positive ones at least, exactly the complete Heyting homomorphisms (open maps of locales) keep everything, and every frame homomorphism out of a classical world is one; small counterexamples for negation, double negation and an infinite "for all" (`WorldTranslation.lean`, `WorldTranslationExamples.lean`); a carried truth decides geometric statements as the old truth decides their translations, while the present need not travel (`BookI/TranslationPoints.lean`)

## Findings so far
(See `paper/paper.md` for the full write-up.)
0. **Uniqueness in the complete form of the onto-logy of worlds is false** (p. 294). Machine-checked counterexample in `Functor.lean`. Relatedly, `F_A` is not a presheaf on elements until one quotients by same atom.
1. **"Real atom" wording.** Badiou defines a real atom via a *single*
   prescribing element (p. 250), but P.2 (p. 252) shows several elements can
   prescribe the same atom. Formalized as existence.
2. **P.6 does not need the postulate.** Badiou says P.6 is built on the
   postulate of materialism (p. 262). The Lean proof uses only Ax. Id.1–2 and
   P.3.
3. **Citation slip in lemma Ψ.** The step `Id(b,x) ∩ Id(b',y) ≤ Id(x,y)`
   (p. 264) is attributed to P.5; it is P.6.
4. **`<` is a preorder, not an order, on elements.** Antisymmetry only holds
   up to "prescribes the same atom" (Badiou flags this on p. 258–259).
   Consequently P.7's envelope is unique only up to that equivalence.
5. **Only P.7 uses the postulate** in Book III §3 (plus the remark that
   localizations are real). Everything else holds for arbitrary T-sets.
6. **Book V: no strong singularity inside one indexing** (pp. 393–395).
   Every singularity satisfies the law that defines a *weak* one; an event
   needs a before/after pair of indexings (`BookV/Event.lean`).
7. **Book V: destruction needs a unique inexistent** (pp. 379, 395).
   `BookV.NoDeath` is an event with no death; under the strict postulate
   destruction is a theorem. Even then, the element that dies can be the
   site itself (`BookV.Swap`).
8. **Book VI: points do not conserve the reverse** (pp. 439–440).
   `BookVI.Chain3.reverse_not_conserved`.
9. **Book VI: the proof of A-int3 omits the homomorphism step** (p. 443);
   `int3_needs_closure` shows the argument fails for non-∩-closed families.
10. **Book VI: the atonic theorem omits `¬ΣE₀ ≠ µ`** (p. 446); filled.
11. **Book VI: Badiou's tensed world `P(E)` is not tensed** (Cantor). No
    finite or classical world is tensed and no world has as many isolates as
    degrees (p. 422); every infinite complete chain is tensed.
12. **Book VI: atonic worlds exist, but Badiou never exhibits one** (p. 420,
    Statement 51). `BookVI.Tree.atonic`: the regular degrees of the binary
    tree (Cohen forcing) form a classical world with no points. The tree's
    own lower-set transcendental has a point per history
    (`Tree.classicization_kills_points`): atony is produced by passing to the
    classical (double-negation) shadow of a world.
13. **Book VI: points "summarize" a world only if it has enough points**
    (pp. 414–415). A classical world is faithfully summarized by its points
    iff it is atomic, and then it is just `P(points)`; its point space is
    discrete (`classical_Int_eq`), so the distinction between "being in" and
    "being an element of" (p. 441) collapses in every classical world (it
    survives in the intuitionistic tree world, `Tree.not_discrete`).
14. **Book I: the present as a predicate is existence** (p. 453). Since
   `Eε = M`, "`π = ε → ( )`" gives `π(x) = Ex` for every `x`
   (`BookI.presentDeg_eq_E`).
15. **Book I: negating the trace is empty after the event** (pp. 57–61). With
   the Greater Logic's `⇒` and `¬`, every `¬ε ⇒ X` is maximal; the obscure
   matheme does not depend on the full body (`BookI.obscure_indep_body`).
16. **`TreatsPoint` holds vacuously on an empty efficacious part** (p. 489);
    `BookI.Treats` adds Badiou's nonemptiness (`BookI.treatsPoint_vacuous`).
17. **Under the strict postulate, treating a point depends only on `T` and the
    point** (pp. 52, 490). The present is independent of the body
    (`BookI.treats_iff_of_strict`, `BookI.present_indep`); classical worlds
    are inactive.
18. **The traces of art, science and love are empty or impossible inside one
    world** (pp. 73–77); across an event they are Book V's absolutization, and
    love abolishes `m ⊥ f` (`BookI.art_trace_isEvent`, `BookI.love_event`).
19. **Textual slips in Book I**: negation listed twice among the operations
    (p. 49); the amorous trace written `u ≤ m, f` in the text (p. 74) but
    `m, f ≤ u` in Table 1.1 (p. 77).
20. **The body contains the dead** (pp. 490, 581): every inexistent is
    incorporated, so "inconsequential" and "active element" must exclude
    them (`BookI.inexistent_mem_body`).
21. **The p. 491 argument for organs fails at both steps**, and "some truths
    are always possible" is false: a classical world admits a truth iff it is
    the four-element algebra; a chain iff its maximum is isolated from below
    (`BookI.p491_second_step_false`, `BookI.boolean_treatable_iff`,
    `BookI.linear_treatable_iff`).
22. **Under the strict postulate, Badiou's conditions 3–5 and "living"
    depend only on the transcendental** (`BookI.consequential_iff_of_strict`,
    `BookI.lives_iff_of_strict`).
23. **"A world is a Grothendieck topos" (p. 295) is true on three of four
    readings.** Badiou's territories are the canonical topology of `T`
    (`frameTopology_eq_canonical`). Up to atoms, objects and relations form a
    category equivalent to sheaves on `T` (`World.equivSheaf`,
    `world_isGrothendieckTopos`). His category exactly as defined is a topos
    under the "single a" reading of p. 250, where the strict postulate is
    Fourman–Scott completeness (`StrictWorld.isGrothendieckTopos`), and not
    under p. 251's reading (`LitWorld.not_isGrothendieckTopos`). The
    category of the atom sheaves themselves is all of `Sh(T)`
    (`atomSheaves_isGrothendieckTopos`).
24. **The postulate of materialism does not change the topos** (note,
    p. 548). Forgetting the postulate is an equivalence
    `World T ≌ IndexedSet T` (`World.equivIndexed`); Badiou's Kronecker
    tactic `A ↦ A*` adds one inexistent, which is an isomorphism in the topos
    (`IndexedSet.kroneckerIso`), though only `A*` is materialist. So being
    materialist is not invariant under isomorphism of the topos.
25. **Being and Event: void-foundation does not characterize ordinals** (p.
    189). `{∅, 2}` is founded by the void alone at every depth and is not an
    ordinal (`BeingAndEvent.voidFoundedNonNatural_spec`). The p. 175
    definition of a site also admits `∅`, which would make every ordinal
    historical; Badiou repairs this on p. 189, and with the repair "nature has
    no sites" is proved (`not_historical_of_natural`).
26. **Being and Event: Badiou's statement of Easton is too narrow** (pp.
    279–280). He requires `|p(λ)|` to be a successor; the real constraint is
    König's `cf(2^λ) > λ`. `ℵ_(ω₁)` is a limit cardinal that passes every ZFC
    constraint (`aleph_omega_one_not_succ`, `aleph_omega_one_meets_koenig`),
    so the errancy of the state is wider than he says. `2^ℵ₀ ≠ ℵ_ω` is proved.
27. **Being and Event: "∅ belongs to every correct set" is false for the
    empty correct part** (p. 366); true for non-empty ones and so for generic
    parts (`isCorrect_empty`, `IsCorrect.bot_mem`, `IsGeneric.nonempty`).
28. **Being and Event: the point of excess does not use foundation** (pp.
    84–85). Badiou's Russell-style proof needs only separation, so the excess
    of the state over the situation holds even where self-belonging events
    exist; under foundation the excess is just `α ∉ α`
    (`point_of_excess`, `russellPart_eq_self`). The indiscernibility theorem
    of Meditations 33–34 is verified exactly as stated (`exists_indiscernible`).
29. **Book VI's points are the points of Book III's topos** (pp. 295,
    438–439). Fiber functors on the site of territories (Mathlib's
    `GrothendieckTopology.Point`) are, up to isomorphism, exactly Badiou's
    points (`SitePoint.toPoint_ofPoint`, `SitePoint.ofPointToPointIso`), and
    the topos has enough points iff Badiou's points summarize the world
    (`SitePoint.hasEnoughPoints_iff`). The explicit atonic world is a
    Grothendieck topos without points (`Tree.site_isEmpty_point`).
30. **The object of truth values of a world is its transcendental** (pp. 173,
    175–176, 537). In the topos of a world, Mathlib's subobject classifier
    (the sheaf of closed sieves) is the transcendental sheaf `p ↦ {q | q ≤ p}`
    (`transcendentalIso`), truth is the maximum (`truth_comp_omegaIso`), and
    the global truth values and the subobjects of `1` are exactly the degrees
    of `T` (`globalTruthValues`, `subobjectTerminalEquiv`). The truth value of
    membership is the largest degree of membership (`le_χ_iff`) and "and" is
    conjunction (`χ_inter`). As a Badiou object it is the pairs `(p, q ≤ p)`
    with `Id = p ∩ p' ∩ (q ⇒ q') ∩ (q' ⇒ q)` (`transcendentalSheaf_Id`); the
    bare `(T, ⇔)` is not an object, since nothing in it inexists
    (`dependenceAppearing_not_materialist`).
31. **The connectives of a world are Badiou's transcendental operations**
    (pp. 175–178). The subobjects of any object are ordered exactly like their
    truth maps (`subobjectOrderIso`), so intersection, union, implication and
    negation of subobjects have as truth values the conjunction, union,
    dependence and reverse (`connectives_val`); implication and negation are
    taken inside the region where the element exists. At an inexistent every
    statement and its negation have value `µ` (`chiMap_val_of_bot`), and
    excluded middle holds for all subobjects exactly when `T` is classical:
    classical worlds are the Boolean toposes (`excludedMiddle_iff`).
32. **The quantifiers of a world: "there exists" is Badiou's envelope, "for
    all" is not his counter-envelope** (pp. 175, 178–181). In the topos of a
    world, `∃` and `∀` along any morphism are the left and right adjoints of
    substitution (`existsMap_le_iff`, `le_forallMap_iff`), and Mathlib's
    image of subobjects is `∃` (`chiMap_exists`). For an object under the
    postulate, the maps to the truth values are exactly the degrees
    `P(a) ≤ Ea` with `P(a) ∩ Id(a, b) ≤ P(b)` (`propertyEquiv`). "There
    exists an `x` such that `P(x)`" then has the value `Σ_a P(a)`, as on
    p. 179 (`existsGlobal_property`), but "for every `x`, `P(x)`" has the
    value `Π_a (Ea ⇒ P(a))` (`forallGlobal_property`). Badiou's
    `ΠA_P = Π_a P(a)` (p. 181) is `µ` for every property of every object,
    since the proper inexistent counts as a counterexample
    (`iInf_property_eq_bot`); "everything exists" is `M` in the topos and `µ`
    on his reading (`forallGlobal_existence`). The two agree when every
    constant exists absolutely, as in Book II's examples.
33. **The fundamental law of the subject is a theorem** (pp. 410–412). Over
    any countable model of ZFC (not only a transitive one), a condition `π`
    forces a statement iff the statement is veridical in every generic
    extension through `π` (`Subject.forces_iff_forall_generic`), and the
    statement is veridical in `S(♀)` iff some condition of `♀` forces it
    (`Subject.fundamental_law`). "π forces λ" is decidable inside `S`, as
    Badiou says (`Subject.forces_definable`); the axioms are forced by `∅`
    and `S(♀)` is again a model (`Subject.generic_extension_models_ZFC`);
    a veridical statement is either a theorem or undecidable
    (`Subject.theorem_or_undecidable`), and CH is undecidable
    (`Subject.CH_independent`), on the vendored `ZFCForcing/` library.
34. **The third of Badiou's three cases is false as printed** (pp. 414,
    416): a statement forced by a condition `π` can be veridical in an
    extension whose generic part does not contain `π`
    (`Subject.printed_case_three_fails`; the same for his 0/1 series in
    `Series.forced_true_without_forcing_condition`). The correct third case:
    forceable but not forced by `∅` iff veridical in some generic extensions
    and erroneous in others (`Subject.forceable_not_forced_iff`).
35. **A truth can modify the veracity of a statement in the situation**
    (p. 406, against Meditation 35's "it is not possible to modify the
    established veracity of a statement"): CH holds in `L` and fails in its
    Cohen extension (`Subject.veracity_modified`). It cannot modify what
    ontology proves. The outcome "nothing forces it in the truth" (p. 407)
    never happens: the conditions deciding a statement are dense, so every
    generic part decides it (`Subject.generic_decides`).
36. **Appendix 7's recapitulated definition breaks the fundamental
    equivalence** (pp. 462–466). With the case split printed on p. 465 the
    forcing of `μ₁ ⊂ μ₂` fails the converse of the equivalence
    (`Series.printed_converse_fails`); Badiou's proof on p. 466 uses the disjunctive
    relation, for which both directions hold (`converse_sub`,
    `ref_eq_iff_exists_forcesEq`). Even repaired, the relation is strong
    forcing: `∅` does not force `μ = μ` (`Series.bot_not_forces_self`).
37. **Appendix 11's construction does not give an antichain** (pp. 474–476):
    the sets `©(βγ)` are incompatible only for the same `β` and compatible
    across `β` in the collapse of Appendix 10 (`CCond.appendix11_gap`). The
    criterion itself is right and follows by counting:
    `|δ| ≤ |α| · ω₀` when each `β` has a denumerable antichain
    (`card_le_mul_of_cover`, `not_cover_of_countable_antichains`).
38. **Appendix 12 is a correct proof of the countable chain condition**
    (pp. 477–479), by induction on the length of conditions, formalized as
    written (`TCond.antichain_countable`). Its example of an infinite
    antichain needs fresh triplets, not merely compatible ones
    (`TCond.printed_antichain_slip`, `TCond.exists_infinite_antichain`).
39. **Negation is not modal for Kunen's forcing** (p. 415). Badiou's clause
    "no condition dominating `π` forces `λ`" is the definition
    (`Subject.forces_not_iff`), but for density-closed forcing `¬¬λ` is
    forced exactly where `λ` is (`Subject.forces_not_not_iff`). Badiou's
    modal reading fits strong forcing, which is what his Appendix 7 relation
    is. Appendix 8's denumerability, transitivity and union check out
    (`Name.countable_image_ref`, `Name.isTransitive_image_ref`,
    `Name.ref_unionName`); its separation step "μ₃ ∈ Sna(μ₁)" (p. 470) does
    not follow as stated and is repaired by `Name.exists_sna_of_mem_ref`.
40. **First-order formulas in a world: the topos computes Badiou's protocol,
    with existence written in** (pp. 181–182, 208, 343). A first-order
    formula over an object means a subobject of a power of the object
    (`sem`; the power is the categorical product, `tupleSheafIsLimit`), and
    its value is given by Kripke–Joyal forcing (`chiMap_sem_val`). Under the
    postulate of materialism the forcing clauses become Badiou's operations
    on the values of the relations at elements, with the existence `E(w)` of
    the tuple written in at atomic formulas, implication, negation and "for
    all" (`force_eltTuple`). Badiou's "it can be done" (p. 182) checks out:
    `(∀x)(∃y)(∀z)ℜ(x, y, z)` has the value
    `Π_a (Ea ⇒ Σ_b (Ea ∩ Eb ∩ Π_c (Ec ⇒ ℜ(a, b, c))))` (`eval_example`).
    Read literally, without the existence terms, the clauses invert two
    sentences: "everything exists" is `M` in the topos and `µ` literally,
    and "something does not exist" is `µ` in the topos and `M` literally
    (`eval_everythingExists`, `eval_somethingInexists`, `evalLiteral_*`).
    The world's logic cannot assert that there is an inexistent, which fits
    Badiou's "existence is … a category of appearing (of logic)" (p. 208).
41. **Badiou's degree of identity is the equality of the world's logic**
    (pp. 243–248, 259). In the topos of a world the diagonal `A ⟶ A × A`
    has, at a pair of elements, the truth value `Id(a, b)`, for every
    `T`-set (`chiMap_eq_eltTuple`). So `a = a` has the value `Ea`, Badiou's
    definition of existence (`eval_selfEq`); existence is definable as
    `∃y (y = a)` (`eval_existsEq`); and `a ‡ b` says that `a = b` holds
    wherever both exist (`compat_iff_chiMap_eq`). Every formula respects
    identity, `φ(w) ∩ Id(w, w') = φ(w') ∩ Id(w, w')` (`eval_inf_IdTuple`):
    Badiou's Ax. α.1 (p. 248) holds for the whole logic, and absolutely
    identical elements are indiscernible even when distinct in being. The
    law of identity `∀x (x = x)` is `M` in the topos, though reflexivity
    fails for elements (p. 244). Read literally, Badiou's clauses give it
    `µ` and make "something is not identical to itself" `M`, as his gloss
    "absolutely non-identical to itself" (p. 247) suggests; his correction
    in the same sentence matches the topos. The subobjects of `1` are `T`
    as orders (`subobjectTerminalOrderIso`).
42. **Badiou's relations between objects are the functional relations of
    the world's logic** (pp. 336–337, 339, 342). With formulas over several
    objects (`WorldSorts.lean`), a world can state of a two-place predicate
    `R ⊆ A × B` that it is total, `(∀x : A)(∃y : B) R(x, y)`, and functional,
    `(∀x)(∀y)(∀y') (R(x, y) ∧ R(x, y') ⇒ y = y')`, with `=` the diagonal.
    The graph of every relation `ρ` (degree `β(ρ(a), b)`) is both, with the
    value `M` (`graph_total`, `graph_functional`; the graph is a predicate
    by P.8, so the postulate on `A` is used). Conversely, when `B` obeys the
    postulate, every predicate that is total and functional to degree `M`
    is the graph of a relation (`exists_relation_of_functional`):
    functionality is Ax. α.2 for the degrees `R(a, -)`, the postulate turns
    that atom into an element `ρ(a)`, totality is `Eρ(a) = Ea`, and the
    conservation of localization comes for free because every predicate
    respects identity. Relations taken up to atoms (`Relation.Equiv`)
    correspond one to one with the total functional subobjects of `A × B`
    (`functional_iff_graph`, `graphSubobject_eq_iff`), also stated in the
    topos (`functional_iff_graph_sem`). So the set-theoretic function in
    Badiou's definition ("the old concept of function", p. 337) is only
    seen by the world up to atoms. The postulate on `B` is needed: from the
    point whose element inexists to a point that exists absolutely, every
    predicate is total and functional but no relation exists, since a
    relation must send the inexistent to an inexistent (p. 342)
    (`materialism_needed`). The degree of functionality is
    `Π_{a,b,b'} (R(a, b) ∩ R(a, b') ⇒ β(b, b'))` (`eval_functionality`).
    Read with Badiou's literal clause for `∀` (p. 181), "every `x` has an
    image" would be `µ` for every predicate, because of the inexistent of
    `A` (`literal_totality`).

43. **Universal exposure is trivial, and the closure of worlds does not give
    products** (pp. 316–321, 340–341, 345–346). As defined on p. 340, a
    universal exponent of `ρ : A → B` is a limit of the one-arrow diagram
    `ρ`, and the source `A` with `id` and `ρ` is always one
    (`Relation.domain_isUniversalExposition`): an exponent `(C, l, m)`
    factors through it by `l`, and only by `l`. So every world is logically
    complete, whatever its objects and its size (`logicallyComplete`), and
    the "second fundamental thesis of materialism" needs no inaccessibility.
    Every universal exponent is isomorphic to the source
    (`IsUniversalExposition.exists_inverse`); Badiou's graph `F_ρ` is the
    source in disguise (`toGraph`, `toGraph_comp_fst`). Read as categorical
    completeness, the thesis holds too, again for every world
    (`World.hasLimits`). The set-theoretic half fails: Lemma 1 uses binary
    union, which the closure conditions of pp. 332–333 do not give. For every
    strong limit `κ > ℵ₀` there is a closed world with exactly `κ` elements,
    the union of the world of Zermelo numerals and the worlds of the ordinals
    below `κ`, containing sets `A`, `B` such that no element of the world
    contains a pair `(a, b)` with `a ∈ A`, `b ∈ B`; so `A × B` and the graph
    of every function `A → B` are missing
    (`Exposure.exists_closedWorld_without_products`). This covers Badiou's
    own "inaccessible" (`ℶ_ω`, `badiouInaccessible_world_without_products`)
    and the standard one (`inaccessible_world_without_products`). A closed
    world has all products iff it is closed under pairs
    (`prod_closed_iff_pair_closed`), and then it has every graph. Badiou's
    pair `{a, {a, b}}` is injective by foundation, as he says (`bpair_inj`),
    but Lemma 1 separates it from `A ∪ P(A ∪ B)`, one power set too low
    (`bpair_not_mem_badiouSet`). Note `paper/notes/exposure.md`.
44. **Which worlds admit a truth: at most two degrees under the maximum**
    (pp. 488–491, 508). Finding 34 answered the question for Boolean
    algebras and chains; this answers it for every transcendental. A Book VI
    point is treatable iff the non-maximal degrees affirming it have a
    largest element `s`, and `s` is then a coatom: the organ of any body
    treating the point has a degree with nothing between it and `M`
    (`treatable_iff_coatom`). Two obstructions follow for every frame: a
    world without coatoms admits no truth (`not_treatable_of_no_coatom`),
    and neither does a world with three coatoms, since two distinct coatoms
    join to `M` and a point respects joins
    (`not_treatable_of_three_coatoms`); nobody lives in such worlds
    (`nobody_lives_of_three_coatoms`). When every degree below `M` lies
    under a coatom and points separate degrees, a truth exists iff the world
    has a degree strictly between `µ` and `M` and at most two coatoms
    (`truth_iff_of_enoughPoints`). Worlds without infinite descending
    chains have enough points (`exists_point_of_not_le`), so this decides
    every finite world (`finite_truth_iff`, `finite_life_possible_iff`).
    For the topology of a `T₁` space (every metric space), a truth exists
    iff the space has exactly two points (`t1_truth_iff`): the line, the
    plane and Cantor space admit none. The grid `Fin 3 × Fin 3`, neither
    Boolean nor linear, admits one (`Grid.treatable`). Note
    `paper/notes/truth-worlds.md`.
45. **The generic extension adds no ordinal: true, but Badiou's proof is
    incomplete** (Meditation 34 §6, p. 385; repeated pp. 428 and 475, where
    Appendix 11 needs it). He shows that the canonical name `μ` of a would-be
    new ordinal `α` has nominal rank at least `α`, so `μ ∉ S`, and concludes
    that "the ordinal α is not named in S". That rules out one name, not every
    name whose value is `α`. The missing step is the rank bound for arbitrary
    names (`Subject.ordinal_subset_nameRank`: a name forced equal to `β̌` has
    nominal rank containing `β`). With it, for any model `S ⊨ ZFC`, an element
    of `S(♀)` is an ordinal iff it is the image of an ordinal of `S`
    (`Subject.ordinals_exactly`); minimality of `α` is not needed.
46. **Cohen's theorem holds for every cardinal `δ > ω₁`, the extension keeps the
    cardinals of `S` and adds none, and Meditation 36's summary has two slips**
    (pp. 420–428). Badiou's goal is to make `|p(ω₀)|` exceed "an absolutely
    indeterminate cardinal δ given in advance" (p. 420), with `δ` kept a cardinal
    (p. 426). Inside the extension Lean proves: some generic part of Cohen's
    conditions over `δ` keeps `δ` a cardinal, injects it into the parts of `ω₀`
    and falsifies CH (`Subject.errancy_of_excess_any`, from the vendored file
    parametrized by `δ`); every cardinal of `S` from `ω₁` on is kept
    (`cohenAt_maintains_cardinals`); every cardinal of the extension comes from
    `S` (`cardinals_of_extension`, using finding 45). The summary's "surpass any
    given cardinal of that extension" (p. 428, item k) has its quantifiers the
    wrong way round: no extension has `|p(ω₀)|` above all of its own cardinals
    (`no_extension_surpasses_every_cardinal`); "given in advance" (p. 420) is the
    right order. P. 424 prints `|p(ω₀)| > |δ|` where the construction proves `≥`;
    the strict form follows from the next cardinal (`errancy_of_excess_surpass`).
    Note `paper/notes/forcing-cohen-any-cardinal.md`.
47. **"The classic sets of active mathematics are all constructible" (p. 303) is
    not a theorem, and the nominalist reason given for the irrefutability of
    constructibility fails as a principle** (Meditation 29 §3, with Meditation
    28, p. 289, and pp. 299–300). Badiou offers the sentence as an "empirical
    aspect" of the hypothesis `V = L`. For the reals and the function spaces it
    says that every real is constructible, which is stronger than the continuum
    hypothesis: a model of ZFC whose reals are all constructible satisfies CH
    (`Constructibility.CH_of_reals_constructible`,
    `CH_of_powerset_omega_constructible`: Gödel's argument relativized, through
    transfer lemmas showing that `L` computes pairs, unions, functions, ordinals
    and `ω` correctly). In the Cohen extension `S(♀)` of Meditation 36, which
    satisfies `¬CH`, some real is not constructible and the set of reals is not a
    constructible set (`cohen_extension_has_nonconstructible_real`,
    `cohen_extension_powerset_not_constructible`). That also answers "How indeed
    can one explicitly define such a multiple without at the same time showing it
    to be constructible?" (p. 300): by quantifying over everything, as in "the
    set of all subsets of `ω`"; only a definition restricted to the level makes a
    part constructible (p. 297). What is true is that ZFC proves no definable set
    non-constructible, since `V = L` is consistent (`VeqL_consistent`), and that
    is the relativization argument Badiou gives next. His p. 310, "rationally
    incalculable", is the correct statement. Note `paper/notes/constructible.md`.
48. **Meditation 29 checks out apart from four slips of exposition** (pp. 298,
    308, 308, 311; Appendix 4). Confirmed in Lean: `L₁ = {∅}`; a constructible
    set first appears at a successor level, as a definable part of the level
    before (the exercise on p. 299, `birthL_succ`); foundation from the levels
    (`birthL_mem_lt`, `InL_not_mem_self`, p. 304); `Con(ZFC) → Con(ZFC + V = L)`
    (`VeqL_consistent`); union and "ordinal" are absolute and every cardinal of the
    universe is a cardinal of `L` (p. 307, `isCardinalM_L_of_isCardinalM`);
    `L ⊨ CH`. The slips: "there is only one such part: {∅}" for `∅` (p. 298);
    `|L_{S(ω_α)}| = ω_{S(α)}` for `L_{ω_{S(α)}}`, and `|pᴸ(ω_α)| < ω_{S(α)}` for
    `≤`, which as printed contradicts Cantor's theorem
    (p. 308, `not_cardLt_powerset_succCardM`); and "the first inaccessible ... is
    the π-th inaccessible" (p. 311), a property of Mahlo cardinals. Appendix 4's
    "maximum of the levels" needs Replacement without saying so. The large
    cardinal claims (Scott, Rowbottom, Ramsey) are correct and rest on the
    literature. Not done: GCH in `L` for every `ω_α`, absoluteness of the level
    function, `Con(ZF) → Con(ZFC)`. Note `paper/notes/constructible.md`.
49. **Logics of Worlds' `⇒` is Badiou's forcing, and the forcing world is a world in
    the book's own sense** (the trace formula `ε ⇒ {St (A) = α}`, p. 72). Reading
    the trace as a condition of a forcing poset and a degree as a set of conditions
    closed under weakening, the dependence of p. 171 is Kunen's forcing relation:
    `(↓ε ⇨ value φ) = M ↔ ε ⊩ φ` (`trace_imp_eq_top_iff`), the reverse is
    forcing negation (`value_not`), "for all" is the meet over the names
    (`value_all`), and the names form an object of the world (`namesAppearing`)
    all of whose degrees of existence are maximal, so the quantifier clause of
    p. 181 that fails in general (Finding 40) is harmless there. Points of the
    world (p. 439) are filters; the generic ones decide sentences as the
    extension does (`filterPoint_value`). Every value is a regular degree
    (`value_isRegular`), so statements live in the Cohen algebra of
    `BookVI/Atonic.lean`, which under Badiou's principle of choice has no point
    (`regular_world_atonic`): a truth is a point of the world of conditions,
    never of the world of statements (`generic_point_not_a_statement_point`).
    A single trace is never generic (`principal_filter_not_generic`), against
    the dictionary's "set of the consequences of the evental trace" (p. 586)
    read literally. The identification is a reading: Logics of Worlds never
    says forcing (classical Kripke–Joyal and Fourman–Scott semantics). Note
    `paper/notes/book1-resurrection-and-political-trace.md`.
50. **The event does not fix the measure; the choice of conditions does** (p. 72,
    "The event fixes it"). In Cohen's world the empty condition already forces
    `¬CH` (`cohen_value_not_CH`, `cohenAt_value_not_CH`) and `CH` has the minimal
    value (`cohen_value_CH`), so `ε ⇒ ¬CH` is maximal for every trace `ε`
    (`cohen_trace_fixes_measure`) and every generic point affirms it
    (`cohen_point_fixes_measure`). Errancy is between choices of conditions over
    one situation (`forcing_notions_differ`); within a world a statement is
    errant iff both it and its negation are forceable (`errant_iff`, the
    "aleatory" case of p. 414). A trace can decide a measure only over a poset
    built for it (a sum of incompatible branches, not formalized).
51. **"Errant or without measure" needs an infinite presentation and is not
    arbitrary** (pp. 69, 70, 357, 549). For finite `A` the measure is `2ⁿ`
    (`finite_measure`); in general the state exceeds the presentation
    (`state_exceeds`, Cantor) and has cofinality above it (`measure_cofinality`,
    König), so for countable `A` it is never `ℵ_ω` (`measure_ne_aleph_omega`).
    "More or less arbitrary cardinality" (p. 549) is true only with the "more
    or less"; "without measure" is true as "unbounded" (Cohen for every
    cardinal, Finding 46).
52. **Resurrection: eternity is cheap and reincorporation is decided by the new
    logic alone** (pp. 65 to 67). Taking a change of world to be a frame
    homomorphism `g : T₂ → T₁` and carrying points by composition, every point
    goes along every translation and carrying composes (`carry`, `carry_comp`):
    "every truth is eternal" and "a circulation of the present" hold, trivially.
    The old point is resurrected iff its non-maximal affirmed degrees have a
    largest element, a coatom of the new transcendental
    (`resurrects_iff_coatom`); two new events over one transcendental
    reincorporate exactly the same fragments (`reincorporates_indep`): the new
    event, trace and body that p. 65 requires do not decide what returns. The
    translations are my modeling choice, the book has none.
53. **A change of transcendental suspends a truth with no act, against p. 66**
    ("That which suspends the consequences of a truth cannot simply amount to a
    change in the rules of appearing"). The two-place world has a treatable
    point; carried into a three-place world it is a point no body can treat,
    since that world has three coatoms (`no_resurrection_into_three_places`),
    and in any world without a truth nothing is resurrected
    (`no_resurrection_of_truthless`). The same point is treatable, untreatable,
    treatable again along two translations (`occultation_and_return`,
    `occultation_and_return_treats`). "Every faithful subject can reincorporate
    the fragment" (p. 66) is true exactly for receiving worlds that admit a truth.
    Observation: a generic part is never named in its situation
    (`generic_not_named`), against occultation by a transcendent Body (pp. 59 to
    60). Acts of denial and occultation have no semantics in the library, so
    whether an act is also needed is untested.
54. **Book I needs uniqueness at exactly one place, the trace, and formula 8 is that
    place.** Under existence alone (`Materialist`, with the trace existing
    maximally) the body treats a point iff the point is treatable and the trace
    has no clone in its body (`treats_iff_of_materialist`); "no clone" is Badiou's
    formula 8 at `ε` and is the injectivity of `atomOf` at `ε` (`noClone_iff`). A
    clone ends every present with no postulate at all (`noClone_of_treats`,
    `not_treats_of_clone`): it affirms every point, so the envelope of the
    efficacious part exists maximally and is no organ. The present of an event is
    the set of treatable points or empty (`present_dichotomy`), and conditions 3
    and 4 hold trivially in the presence of a clone while 5 fails
    (`consequential_iff_of_materialist`, `active_iff_of_materialist`,
    `organic_iff_of_materialist`). Badiou's claim that the formal distortion of the
    postulate has no consequences (p. 534) is false for treatment as written.
55. **Read "other than `ε`" up to atoms and uniqueness is not needed**
    (`treatsR_iff`): the body treats a point iff it is treatable, from existence
    alone, in fact from restriction of the trace (`Localizes`) and gluing in the
    body (`Envelopes`), both consequences of the postulate. The literal notion of
    treating is not invariant under isomorphism of worlds: doubling every element
    gives an isomorphic object of `World T` (`thickenIso`) whose present is empty
    over the three-element chain, while the original treats "at least 1"
    (`doubled_chain`).
56. **Without existence the body matters, in both directions.** A body that lacks
    degrees treats a point that no materialist body can
    (`treated_not_treatable`), and a trace alone treats nothing in a world that
    has a truth (`treatable_not_treated`); neither is materialist. This is a
    first answer to "make the body matter" (paper Section 19.1, item 1), at the
    price that the dependence is on presentation, since every `T`-set is
    isomorphic in the topos to a materialist one.
57. **The negative results of Book I need only restriction of the trace.** If the
    trace can be restricted to every degree, a treated point is treatable
    (`treatable_of_treats_of_localizes`), so no truth in a classical world other
    than the four-element one and every "nobody lives" result hold without the
    full or strict postulate (`not_lives_of_localizes`,
    `classical_nobody_lives_of_localizes`).
58. **Veilahti's two halves are both automatic in Badiou's format, so they cannot
    be tested inside the library; the cut that bites is existence against
    uniqueness.** `World T` is equivalent to `Sh(T)`, which is localic, and arrows
    are determined by atoms (`World.hom_ext_atoms`): Grothendieck and atomistic
    hold for every `T`. The postulate's own halves are the map `a ↦ Id(a, ·)` being
    onto and one-to-one (`strictMaterialist_iff`), which is p. 251 against the
    reinforcement Badiou reports on pp. 534 to 535. Two statements of Veilahti as I
    could read them (through a summarizing fetch tool, not the text) fail as
    reported: that a geometric morphism to the sets makes a topos Grothendieck
    (it must be bounded) and that "bounded iff SG" (`Sets^G` is bounded and fails
    SG; for a Grothendieck topos SG is localic). The substance of his split is
    standard.

59. **Badiou's protocol of evaluation does not need the postulate of
    materialism** (pp. 181–182, 250–251, 548). `WorldFormulas.lean` computed the
    topos value of a first-order formula by Badiou's operations with existence
    written in, for objects that obey the postulate. The postulate was used at
    one place only: when "there exists" and "for all" run over all sections of
    the sheaf of atoms, to say that each section is the atom of an element. For
    any function of appearing every atom is the join of the real atoms localized
    to its own degrees (`isAtom_apply_eq_iSup`) and a truth map is local, so a
    ghost atom (a piece of an element that no element has, as in Kronecker's
    indexing, p. 548) never changes a join or a meet. Hence `force_eltTuple'`
    and `sentence_val'` hold for every object: the logic of a world does not
    depend on the postulate; what the postulate buys is that sections are
    elements, which matters for relations between objects and for points. This
    is Fourman and Scott's `Ω`-set semantics in the library's packaging, and it
    sharpens Findings 24 and 40. Note `paper/notes/world-translations.md`.
60. **Geometric statements travel along every change of world, positive ones
    can only gain** (pp. 66–67, 76, 171–172, 521). Model (mine): a change of
    world is a frame homomorphism `g : T₂ → T₁`, and an object `(A, Id)` of the
    new world is read in the old one as `(A, g ∘ Id)` (`Appearing.translate`,
    Fourman and Scott's inverse image; the result need not obey the postulate and
    needs none). For formulas built from relations by "and", "or" and "there
    exists" (`IsGeom`) the value in the translated object is exactly `g` of the
    new value (`evalR_translate_of_geom`; in the topos,
    `force_translate_of_geom`). For those that also use "for all", and "implies"
    or "not" with a geometric hypothesis (`IsPos`), it is at least that
    (`le_evalR_translate_of_pos`). So a dependence between geometric statements
    is carried (`dependence_carried`: `p ⇒ q = M` iff `p ≤ q`, p. 171), and a
    positive sentence that is absolutely true stays absolutely true
    (`sentence_carried_of_pos`), "all `A` are `B`" for geometric `A`, `B`
    included.
61. **Denials, double denials and infinite "for all" do not travel**
    (`WorldTranslationExamples.lean`). Read the three-valued chain `0 < m < M`
    in the four-valued classical world with `m ↦ {true}` (`chainHom`). A
    proposition of degree `m` has the reverse `0` in the chain and `{false}`
    after translation (`neg_not_kept`, strictly more), and "not not `R`" is
    absolutely true in the chain and holds only at `true` after
    (`double_neg_truth_lost`): a truth is lost by a change of logic. Read the
    chain `… < 2 < 1 < 0` with a least element at infinity in the two-valued
    world by `x ↦ (x ≠ µ)` (`finiteHom`, which is a point of the chain, so a
    truth in Book VI's sense): in the countable object, "every `n` is large",
    with `n` large to the degree `n`, has the value `µ`, and after translation
    `M` (`forall_not_kept`). The point affirms every instance and not the
    universal statement: a point is a model of the geometric fragment only,
    which is what Book VI's definition (preserve `∩` and `Σ`, p. 438) builds in.
62. **A translation keeps the whole logic exactly when it is an open map of
    locales, and out of a classical world every translation does**
    (`preservesLogic_iff`, `isCompleteHeyting_of_boolean`). A frame
    homomorphism `g` gives the translated value `g(‖φ‖)` for every formula,
    every object of every world over `T₂` and every interpretation of the
    relations iff it preserves dependence (`⇨`) and arbitrary meets, that is,
    iff it is a complete Heyting homomorphism, which is the standard
    definition of an open locale map (nLab, "open morphism"; the equivalence
    is cited, not formalized). The two formulas "`R` implies `S`" and "for all
    `x`, `R(x)`" each force one of the two properties
    (`PreservesLogic.map_himp`, `PreservesLogic.map_iInf`). When the transcendental
    of the world being read is a complete Boolean algebra, every frame
    homomorphism out of it is complete Heyting: the losses of Finding 61 need a
    non-classical world.
63. **The invariants travel, the present does not** (pp. 65–67, 76, 520–521;
    `BookI/TranslationPoints.lean`). The old truth `x`, carried to the new
    world by `carry g x = x ∘ g`, decides the geometric statements about the
    objects of the new world exactly as `x` decides their translations
    (`stalk_geom`; one way for positive ones, `stalk_pos`; and `Stalk`: what the
    old truth sees of the translated object is what the carried truth sees of
    the new one, `stalk_translate`). Along the translation of the two-place
    world into the three-place world this holds for every object of the new
    world, and still no body there treats the truth
    (`invariants_travel_but_not_the_present`, with
    `no_resurrection_into_three_places`). On the reading, mine, that Badiou's
    "invariants", "the conjunction of four predicates: equality, confidence,
    will and terror" (p. 521), are geometric statements, they cross every change
    of world, while what does not cross (being treatable, negations, infinite
    universals) is decided by the new logic. This refines Findings 52 and 53.
    The text defines neither invariants nor a map between worlds, and calls
    worlds "disjoined" (p. 520).
64. **Book VI's points are exactly the prime degrees** (pp. 438–445;
    `BookI/TruthClassification.lean`). A point `φ` is determined by `ΣE₀`, the
    envelope of the degrees it sends to `0` (p. 445), and this degree is
    *prime*: it is not `M`, and `p ∩ q ≤ ΣE₀` only if `p ≤ ΣE₀` or `q ≤ ΣE₀`.
    Conversely every prime degree `z` gives the point "not below `z`"
    (`pointEquivPrime : Point T ≃ {z // InfPrime z}`, `infPrime_zeroEnv`,
    `pointOfPrime`). This is the standard identification of the points of a
    frame with its prime elements, here for Badiou's own definition. Every
    coatom is prime (`infPrime_of_isCoatom`). Badiou does not state it.
65. **Which worlds admit a truth: the complete answer** (pp. 488–491, 508;
    `admitsTruth_iff`, `admitsTruth_iff_pair`). With no hypothesis on the
    transcendental (no coatomicity, no enough points), a world admits a truth
    iff either **(A)** its maximum is isolated (the degrees other than `M` have
    a greatest element `s`) and some prime degree lies strictly below `s`, that
    is, the world of the degrees under `s` has a point, or **(B)** two distinct
    coatoms cover every degree other than `M`. Equivalently: there are a coatom
    `s` and a prime degree `z`, with `s` not below `z`, such that every degree
    other than `M` lies under `z` or under `s`. This completes Finding 51
    (`truth_iff_of_enoughPoints`, `finite_truth_iff`, `t1_truth_iff` are special
    cases) and closes the last open case of paper Section 19.1, item 7. In a
    strict post-evental world, someone lives iff the transcendental satisfies (A)
    or (B) (`life_possible_iff_classification`). Badiou's "some truths are
    therefore always possible" (p. 491) holds exactly in these worlds.
66. **Two scales yes, three scales never** (`not_admitsTruth_of_three`,
    `admitsTruth_prod_iff`, `not_admitsTruth_pi`). Three degrees other than
    `M`, any two of which join to `M`, forbid every truth in any world (three
    coatoms are the special case of Finding 51). A product of two non-trivial
    worlds admits a truth iff both factors have an isolated maximum; a product
    with three non-trivial factors, in any indexing, admits none, whatever the
    other factors are. This formalizes the paper's claim about "finitely many
    independent scales" for two factors and for three or more; the grid
    `Fin 3 × Fin 3`, the four-element algebra and the cube `2 × 2 × 2` come out
    as one-line checks (`admitsTruth_grid`, `admitsTruth_bool_prod`,
    `not_admitsTruth_cube`).
67. **A new maximum, and why both side conditions are needed**
    (`admitsTruth_newTop_iff`, `necessary_not_sufficient`, `atonic_two_two`,
    `atonic_newTop`). Adding a new maximum on top of a world gives a world that
    admits a truth iff the old world has a point. So the atonic world of
    `BookVI/Atonic.lean` with a new maximum on top has a degree strictly between
    `µ` and `M`, exactly one coatom, is coatomic, and admits no truth; its only
    point affirms nothing but `M`, so the world does not have enough points
    (`not_enoughPoints_newTop_atonic`). And `2 × 2 × B` with `B` an atomless
    complete Boolean algebra (the atonic world again) has two coatoms and an
    intermediate degree and no truth; it is not coatomic. Each hypothesis of
    `truth_iff_of_enoughPoints` is therefore needed. Both "argued, not
    formalized" remarks of paper Section 14.5 are now theorems.
