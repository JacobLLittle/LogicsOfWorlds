# Forcing: Meditations 35–36 and Appendices 7–12 of *Being and Event*

*Folded into paper.md, Part IV, Sections 26–27 (Findings 41–47, Remarks R8–R9) (2026-12-15).*

*Originally a note for the paper. Lean files:
`BeingAndEvent/Subject.lean`, `BeingAndEvent/RankZero.lean`,
`BeingAndEvent/Extension.lean`, `BeingAndEvent/CohenConditions.lean`, and the
vendored library `ZFCForcing/`. Page numbers are those of the Continuum
translation (Feltham, 2005), read off the printed footers.*

## 0. What this note covers, and the verdict in brief

Meditations 33–34 (already formalized in `Generic.lean`, `Series.lean`,
`Names.lean`) give Badiou's account of the generic part `♀` and of names.
Meditations 35 and 36 are where the generic becomes a *subject*. Meditation 36
opens by announcing what ontology can do here: it can "help think the type of
being to which the fundamental law of the subject corresponds, which is to say
forcing" (p. 410). Meditation 35 draws the philosophical consequences in
advance ("decision of an undecidable, disqualification, principle of
inexistents", pp. 406–409). The appendices 7–12 carry the calculations that
the meditations only sketch.

Until now the project could not check these pages, because they need a model
of ZFC inside Lean, a forcing relation defined over it, and the theorem that
the generic extension is again a model of ZFC. That machinery now exists in
Lean 4, and this note reports what happens when Badiou's claims are run
through it.

The verdict, claim by claim, is in the table below. In one sentence: the
fundamental law of the subject, the consistency arguments, the independence
of the continuum hypothesis and the maintenance of cardinals all check out,
while several of Badiou's own glosses on them do not. The errors all point the
same way. Badiou ties the veracity of a statement in `S(♀)` too closely to the
membership of one *particular* condition in `♀`, and he lets "veridical"
slide between "true in the situation" and "proved by ontology".

| Claim (page) | Verdict | Lean |
|---|---|---|
| Fundamental law: forcing ↔ veracity (pp. 411–412) | confirmed, both forms | `Subject.fundamental_law`, `Subject.forces_iff_forall_generic` |
| "π forces λ" is verifiable in `S` (p. 412) | confirmed (definability lemma) | `Subject.forces_definable` |
| Forcing of negation (p. 415) | confirmed; double negation collapses for Kunen's forcing | `Subject.forces_not_iff`, `Subject.forces_not_not_iff` |
| Three cases: forced by `∅` / not forceable (pp. 414, 416) | confirmed, with converses | `Subject.forces_one_iff`, `Subject.not_forceable_iff` |
| Third case: forced by `π`, so "erroneous in others (when ¬(π ∈ ♀))" (pp. 414, 416) | **false** | `Subject.printed_case_three_fails`, `Series.forced_true_without_forcing_condition` |
| Axioms forced by `∅`; `S(♀)` quasi-complete (p. 416, App. 8) | confirmed | `Subject.axioms_forced_by_one`, `Subject.generic_extension_models_ZFC` |
| Consistency; "theorem or undecidable" (pp. 418–419) | confirmed | `Subject.consistent_of_veridical`, `Subject.theorem_or_undecidable` |
| CH is undecidable (pp. 419–427) | confirmed | `Subject.CH_independent`, `Subject.errancy_of_excess` |
| A truth cannot modify established veracity (p. 406) | **false** for veracity in `S`; true for theorems | `Subject.veracity_modified` |
| Third outcome: "nothing forces it in the truth" (p. 407) | **impossible** for a generic truth | `Subject.generic_decides`, `Subject.decide_dense` |
| Nothing disappears (p. 407); principle of inexistents (p. 409) | confirmed (ontological instance) | `Subject.nothing_disappears`, `Subject.principle_of_inexistents` |
| App. 7: forcing of equality for rank-0 names (pp. 462–466) | printed definition breaks the equivalence; the proof uses a different (repaired) one | `RankZero.lean` |
| App. 8: denumerable, transitive, union (pp. 466–469) | confirmed | `Name.countable_image_ref`, `Name.isTransitive_image_ref`, `Name.ref_unionName` |
| App. 8: separation, "one can infer that μ₃ ∈ Sna(μ₁)" (p. 470) | invalid step, easily repaired | `Name.sna_slip`, `Name.exists_sna_of_mem_ref` |
| App. 9–10: `δ` distinct Cohen parts; the collapse (pp. 471–474) | confirmed | `TCond.exists_generic_parts`, `CCond.exists_generic_onto` |
| App. 11: the antichain criterion (pp. 474–476) | conclusion right, construction wrong | `CCond.appendix11_gap`, `card_le_mul_of_cover` |
| App. 12: antichains are denumerable (pp. 477–479) | confirmed; example needs fresh triplets | `TCond.antichain_countable`, `TCond.printed_antichain_slip` |
| Cardinals maintained by Cohen's conditions (p. 426) | confirmed | `Subject.cohen_maintains_cardinals` |

Every theorem named here is proved without `sorry` and depends only on the
three standard axioms of Lean's classical mathematics (`propext`,
`Classical.choice`, `Quot.sound`).

## 1. The route: a forcing library for Lean

There are four earlier attempts at forcing in Lean. Han and van Doorn's
*Flypitch* (Lean 3, 2019–2020) proved the independence of the continuum
hypothesis with Boolean-valued models; it is written for Lean 3 and Mathlib 3
and would need a full port. Two recent Lean 4 projects stop short of Cohen's
theorem: Cameron Freer's `forcing` (truth lemma, no independence result) and
Steve Moc's `boolean-valued-analysis` (the axioms of ZFC in `V^𝔹`, no CH).
The fourth, Chucheng Xiang's `zfc-forcing-lean` (Lean 4, December 2026,
Apache 2.0), does everything Meditation 36 needs, sorry-free: countable
models of ZFC as first-order structures in Mathlib's model theory, Kunen's
forcing relation, the definability and truth lemmas, the generic extension as
a model of ZFC, chain-condition preservation of cardinals, Cohen forcing
`Add(ω, ω₂)` with `¬CH` in the extension, and Gödel's constructible universe
with `CH`. It builds on this project's toolchain without changes.

So we vendored its forcing core into `ZFCForcing/` (about 25,000 lines; the
provenance, licence and the few mechanical changes are in
`ZFCForcing/README.md`). **None of the mathematics in that directory is ours**,
and the paper should credit it. What is ours is the Badiou layer: the
dictionary below, the restatement of each claim in his words, the
counterexamples, and the combinatorics of the appendices, which we check
directly on Badiou's own conditions (triplets) rather than on the library's
encoding.

The dictionary:

| Badiou | Lean |
|---|---|
| quasi-complete situation `S` | `M` with `[L_ZFC.Structure M] [M ⊨ ZFC]` |
| `S` denumerable "for the ontologist" | `[Countable M]` |
| conditions `©` | `ℙ : ForcingPoset M` (an internal preorder) |
| "π₂ dominates π₁" (`π₁ ⊂ π₂`) | `ple ℙ π₂ π₁` |
| the minimal condition `∅` | `ℙ.one` |
| generic part `♀` | `G` with `IsGenericFilter ℙ G` |
| names | `PName ℙ` |
| generic extension `S(♀)` | `ForcingExt ℙ hG` |
| canonical names `μ(a)` | `checkM ℙ a`, with `embedG ℙ hG : M → ForcingExt ℙ hG` |
| `π ≡ λ` (π forces λ) | `Forces ℙ π λ xs` |

Two differences from Badiou's setting should be stated in the paper. First,
the library does not require `M` to be transitive or even well-founded: `M`
is any countable model of ZFC, and `S(♀)` is built as a quotient of the names.
Badiou's "denumerable transitive model" is a special case, so every
confirmation below holds a fortiori in his setting. Second, the library's
forcing relation is Kunen's ("weak forcing"), which is closed under density:
if densely many conditions below `π` force `λ`, so does `π`. Badiou's own
atomic clauses (Appendix 7) are not closed under density, which matters in
Sections 3 and 7.

## 2. The fundamental law of the subject (pp. 410–412)

Badiou states what forcing must do in two bullet points: "if a condition π
forces a statement on the names, then, for any generic part ♀ such that
π ∈ ♀, the same statement, this time bearing on the referential value of the
names, is veridical in the generic extension S(♀)"; and "reciprocally, if a
statement is veridical in a generic extension S(♀), there exists a condition
π such that π ∈ ♀ and π forces the statement" (p. 412). Then he condenses
them: "the relation of forcing between π and the statement A applied to the
names is equivalent to the veracity of the statement A in any generic
extension S(♀) such that π ∈ ♀" (p. 412).

These are two different theorems, and both hold.

* The two bullet points together are the **truth lemma**: a formula is true
  in `S(♀)` of the referents of some names iff some condition of `♀` forces
  it of the names (`Subject.fundamental_law`).
* The condensed form is a **semantic characterization** of forcing: `π`
  forces `λ` iff `λ` is true in every generic extension whose generic part
  contains `π` (`Subject.forces_iff_forall_generic`). This needs more than
  the truth lemma. Going from right to left, one must find, below every
  condition `q` that dominates `π`, a condition forcing `λ`; the proof builds a
  generic part through `q` (possible because `S` is denumerable), uses the
  truth lemma there, and then the density closure of forcing. So Badiou's
  condensed form is true exactly in his setting, for a denumerable situation,
  and the denumerability is doing work.

"Since the relation 'π forces λ' is verifiable in the situation S, we become
masters of the possible veracity of a formula in the extension S(♀) without
'exiting' from the fundamental situation" (p. 412). The mathematical content
is the **definability lemma**: for each formula, the relation "π forces it of
these names" is defined by a formula inside `S` (`Subject.forces_definable`).
This is what makes forcing a resource of the "inhabitant" of `S`, Badiou's
figure for the subject, who "forces veracity at the point of the
indiscernible ... with the nominal resources of the situation alone"
(p. 411).

**Implication for the paper.** Badiou's central philosophical claim about
forcing, that a subject working only with the names of the situation can
determine what will be true in a situation it cannot see, is a theorem, in
precisely the two forms in which he states it.

## 3. Negation: modal or not? (p. 415)

Badiou derives the forcing of negation from a consistency requirement (if
`π₁` forces `A` and `π₂` dominates `π₁`, `π₂` cannot force `¬A`) and then
defines: "π forces ¬(A) if no condition dominating π forces A" (p. 415),
written `[π ≡ ¬(A)] ↔ [(π ⊂ π₁) → ¬(π₁ ≡ A)]`. This is word for word the
library's clause (`Subject.forces_not_iff` is proved by `Iff.rfl`), and the
consistency requirement holds (`Subject.not_forces_not_of_forces`).

He then gives it a philosophical reading: "Negation, here, is based on there
being no stronger ... condition of the indiscernible which forces the
affirmation"; "it is possible to deny once one is not constrained to affirm.
This modality of the negative is characteristic of subjective or post-evental
negation" (p. 415).

The formalization adds a precise qualification. With Kunen's forcing, which
is closed under density, double negation is not modal at all: a condition
forces `¬¬A` exactly when it forces `A` (`Subject.forces_not_not_iff`). The
generic extension is a classical model, and its forcing relation inherits
classical logic. Badiou's modal reading is accurate for the other standard
version, "strong" forcing, where atomic clauses are not closed under density;
there `¬¬A` is forced wherever `A` is forced densely, which is weaker than
forcing `A`. His own Appendix 7 relation is of that strong kind (Section 7
below: the minimal condition does not force `μ = μ`). So the "modality of the
negative" is a feature of one presentation of forcing, not of forcing as
such; at the level of truth in `S(♀)` there is no modal residue.

This is worth connecting to *Logics of Worlds*, where negation is the
Heyting "reverse" and genuinely non-classical (paper §11.5). Forcing's
negation, by contrast, ends classical: the subject of *Being and Event* lives
in a Boolean universe.

## 4. The three cases (pp. 414, 416)

After the equality case Badiou lists "three possibilities" (p. 414) and
repeats them for every formula (p. 416):

* "the formula λ, forced by ∅, is veridical in any extension S(♀)";
* "the formula λ, which is not forceable (there does not exist any π such
  that π ≡ λ), is not veridical in any extension S(♀)";
* "the formula λ, forced by a condition π, is veridical in certain extensions
  S(♀), those in which π ∈ ♀, and not in others" (p. 416); on p. 414,
  "erroneous in others (when ¬(π₁ ∈ ♀))".

The first two are right, and over a denumerable situation they have
converses: `∅` forces `λ` iff `λ` holds in every generic extension
(`Subject.forces_one_iff`), and `λ` is not forceable iff it holds in none
(`Subject.not_forceable_iff`).

The third is wrong. It says that if `π` forces `λ`, then `λ` fails in the
extensions whose generic part avoids `π`. Forcing gives a sufficient
condition for veracity, not a necessary one: `λ` may be forced, in the same
way, by other conditions incompatible with `π`. Counterexample
(`Subject.printed_case_three_fails`): over any denumerable situation whose
conditions satisfy Badiou's principle d ("every condition is dominated by two
incompatible conditions", p. 365), take three pairwise incompatible conditions
`π₁, π₂, ρ` and the statement "`π₁ ∈ ♀` or `π₂ ∈ ♀`" (on the canonical names
of `π₁`, `π₂` and the name of `♀`). Then `π₁` forces it; `∅` does not (it
fails in any extension through `ρ`), so it falls under Badiou's third case;
and it is veridical in every extension through `π₂`, whose generic part does
not contain `π₁`. The same failure already occurs in Badiou's own calculus of
Appendix 7, with his 0/1 series (`Series.forced_true_without_forcing_condition`).

The correct third case is about extensions, not about a condition: a formula
is forceable but not forced by `∅` iff it is veridical in some generic
extensions and erroneous in others (`Subject.forceable_not_forced_iff`). This
is the "aleatory field" Badiou wants (p. 414), and it is exactly what he
needs for undecidability. Nothing in his argument depends on the false
clause; but the clause matters philosophically, because it is where he makes
a truth's verdict hang on the presence of *one* term in the generic
procedure. What decides `λ` is the whole generic part meeting a domination
(Section 6 below), not the enquiry into one particular term.

## 5. Consistency and undecidability (pp. 416–419)

"These axioms are all forced by ∅; they are therefore veridical in any generic
extension" (p. 416): confirmed (`Subject.axioms_forced_by_one`), and the
library proves the full theorem behind Badiou's Appendix 8, that `S(♀)` is a
model of ZFC (`Subject.generic_extension_models_ZFC`), including the powerset
and replacement axioms whose verification Badiou "leave[s] aside" (p. 470).

Section 3 of Meditation 36 argues that "if a statement A is veridical in
S(♀), set theory ... supplemented by the formula A is consistent, once ST is"
(p. 418), and gives a second proof through forcing: a condition forcing both
`A` and `¬A` would be "a contradiction expressed in the language of the
situation S". Both check out (`Subject.consistent_of_veridical`,
`Subject.not_forces_and_forces_not`). So does the conclusion: "a veridical
statement A in a generic extension S(♀) is either a theorem of ontology or a
statement undecidable by ontology" (p. 419; `Subject.theorem_or_undecidable`).
Here "theorem" is read semantically (true in every model of ZFC), which
Gödel's completeness theorem identifies with provability; Mathlib has no
proof calculus for first-order logic, so the semantic reading is the honest
one. A related claim of Meditation 35 also holds in its consistency reading:
if some conditions force a sentence and others its negation, both the
sentence and its negation are consistent with ZFC
(`Subject.undecidable_of_forced_both`).

The application: CH is independent of ZFC (`Subject.CH_independent`), from
Gödel's `L` for one direction and Cohen's extension for the other
(`Subject.errancy_of_excess`). One technical remark for the paper: Lean
*proves* the consistency of ZFC (the library's `ZFC_consistent`, from the
model `ZFSet`), because Lean's type theory is stronger than ZFC. So the
independence is an outright theorem here, not a relative consistency result.

The library as vendored does Cohen's theorem for `δ = ω₂`, while Badiou takes "an
indeterminate cardinal of S, such that it is superior to ω₀" (p. 420). The
combinatorial core for arbitrary `δ` is checked in `CohenConditions.lean`
(Section 9). The statement inside `S(♀)` for arbitrary `δ` was first left open
and is now done: see `paper/notes/forcing-cohen-any-cardinal.md` (the Cohen file
of the library is parametrized by `δ`, `Subject.errancy_of_excess_any`).

## 6. Meditation 35: deciding the undecidable (pp. 406–409)

Meditation 35, §5, gives "three examples" of what a subject can know through
forcing. They are where Badiou's philosophy of the subject is most directly
tied to the mathematics, so they deserve the most care.

**(a) The undecidable (pp. 406–407).** "Suppose that a statement of the
subject-language is such that certain terms force it and others force its
negation. What can be known is that this statement is undecidable in the
situation." Badiou's reason: "it is not possible to modify the established
veracity of a statement by adding to a situation a truth of that situation;
for that would mean that in truth the statement was not veridical in the
situation. Truth is subtracted from knowledge, but it does not contradict
it" (p. 406).

The sentence "it is not possible to modify the established veracity of a
statement" has two readings, and they come apart.

* If "veridical" means *proved by ontology* (a theorem of ZFC), it is true:
  theorems hold in every generic extension, and a sentence that some
  condition forces and some condition refutes is consistent both ways
  (`Subject.undecidable_of_forced_both`).
* If "veridical" means *true in the situation S*, which is how Badiou uses
  the word everywhere else ("veridical in S(♀)"), it is false. There is a
  denumerable quasi-complete situation in which the continuum hypothesis is
  veridical (the constructible universe of a countable model) and a generic
  extension of it in which it is erroneous (`Subject.veracity_modified`).
  Adding a truth to the situation modified the established veracity of CH.

The second reading is also refuted by Badiou himself. Two pages later he
says that after the generic supplementation "quantitative evaluations and
hierarchies may be upset in the new situation" (p. 408), and Meditation 36,
§5 shows a cardinal of `S` "absented" in `S(♀)` (p. 424): "`δ` is a cardinal"
is veridical in `S` and erroneous in `S(♀)`. So the text needs the first
reading, and with it the conclusion should be "undecidable *by ontology*",
not "undecidable *in the situation*": the situation itself decides every
sentence.

Badiou then lists three outcomes: the statement "will have been veridical",
"will have been erroneous", "or it will have remained undecidable (if the
terms which force it, negatively and positively, are both investigated as
unconnected to the name of the event, and thus nothing forces it in the truth
which results from such a procedure)" (p. 407). The third outcome cannot
happen. In every generic extension some condition of `♀` forces the statement
or forces its negation (`Subject.generic_decides`), because the conditions
deciding a statement form a domination (`Subject.decide_dense`) and a generic
part meets every domination of the situation. "Undecidable" can describe a
finite stage of the procedure, when the enquiries made so far contain no
deciding term. It cannot describe the truth that results. A generic truth
decides everything; the subject's undecidable is always decided in the end,
one way or the other.

**(b) Nothing disappears (pp. 407–408).** "All the multiples of the
fundamental situation are also presented in the new situation. They cannot
disappear": confirmed. The canonical names embed `S` into `S(♀)`, injectively,
preserving and reflecting belonging (`Subject.nothing_disappears`). What can
change is qualification ("disqualification", p. 408), as the absenting of a
cardinal shows.

**(c) The principle of inexistents (p. 409).** "If a presentation's
qualification in the new situation is linked to an inexistence, then this
presentation was already qualified thus in the ancient situation." The
mathematical content is a downward absoluteness: a property of the form
"there is no `x` such that ..." (with an absolute matrix) that holds in
`S(♀)` of a multiple of `S` already holds in `S`, since any witness in `S`
would still be a witness in `S(♀)`. Its central instance in Meditation 36 is
"being a cardinal" (no one-to-one correspondence with a smaller ordinal): a
multiple of `S` that is a cardinal in `S(♀)` was a cardinal in `S`
(`Subject.principle_of_inexistents`). Confirmed. Note that it is one-way, as
Badiou says ("a subject can bring to bear a disqualification, but never a
de-singularization"): the converse fails, which is exactly the absenting of
cardinals.

## 7. Appendix 7: forcing equality for names of rank 0 (pp. 462–466)

Appendix 7 is Badiou's one worked calculation of a forcing relation. Names of
nominal rank 0 are sets of pairs `⟨∅, π⟩`, so a rank-0 name is determined by
the set `App(μ)` of its conditions, and its referent is `{∅}` if one of them is
in `♀` and `∅` otherwise. Badiou defines `Inc(μ₁)`, the conditions
incompatible with every condition of `μ₁`, and poses `[π ≡ (μ₁ = ∅)] ↔
π ∈ Inc(μ₁)` (p. 463). For inclusion he introduces "reserves of domination"
(`R` is one for `π` if some condition of `R` is dominated by `π`, p. 464) and
recapitulates (p. 465): `π₃` forces `μ₁ ⊂ μ₂` iff `π₃ ∈ Inc(μ₁)` *if
`Inc(μ₁) ≠ ∅`*, and iff `App(μ₁)` and `App(μ₂)` are reserves of domination for
`π₃` *if `Inc(μ₁) = ∅`*. Equality is forcing of both inclusions.

The direct proposition (forcing implies veracity) holds (`ref_eq_of_forcesEq`).
The equivalence does not hold for the printed relation, because of the case
split. When `Inc(μ)` is not empty and `♀` contains a condition of `μ`, no
condition of `♀` forces `μ ⊂ μ`, although `R♀(μ) ⊂ R♀(μ)` is trivially
veridical (`Series.printed_converse_fails`, with `μ = {⟨∅, <1>⟩}`).

Badiou writes out the converse only for `R♀(μ₁) = ∅` ("For the reciprocal
proposition, however, we will only treat the case in which R♀(μ₁) = ∅",
p. 462), and that converse is true (`converse_empty`). But his proof passes
through the broken clause. Its "key point" (p. 466) is that the conditions
forcing `μ₁ = ∅` or `μ₁ = [{∅},∅]` form a domination, and for this he takes a
condition `π₄` dominating a condition of `App(μ₁)` and says it forces
`μ₁ = [{∅},∅]` "because App(μ₁) and App[{∅},∅] are reserves of domination for
π₄". Under the printed case split this is wrong whenever `Inc(μ₁)` is not
empty (`printed_proof_step_fails`). The proof is a correct proof for the
*disjunctive* relation that drops the case split (`π ∈ Inc(μ₁)` **or** both
reserves), and for that relation the full equivalence holds for rank-0 names
(`ref_eq_iff_exists_forcesEq`). So the repair is to read the recapitulation
as a disjunction.

Even repaired, this relation is not closed under density: the minimal
condition does not force `μ = μ`, which is veridical in every extension
(`Series.bot_not_forces_self`). So for Badiou's own relation the first of the
three cases of p. 414 does not even capture "veridical in every extension":
it is a strong forcing, in the sense of Section 3.

## 8. Appendix 8: the generic extension is quasi-complete (pp. 466–470)

Badiou checks four points. On the external calculus of names of
`Names.lean`:

* "If S is denumerable so is S(♀)" (p. 467): the referents of a denumerable
  set of names form a denumerable set (`Name.countable_image_ref`).
* Transitivity (p. 467): if the names of `S` contain the names that figure in
  each of them, the referents form a transitive set
  (`Name.isTransitive_image_ref`).
* The union name `μ₄ = {<μ₃,π₃> / ∃<μ₂,π₁> ∈ μ₁ [(∃π₂)<μ₃,π₂> ∈ μ₂ & π₂ ⊂ π₃ &
  π₁ ⊂ π₃]}` (p. 468) refers to the union: `R♀(μ₄) = ∪R♀(μ₁)` for every
  correct part (`Name.ref_unionName`). The proof uses both rules of correct
  parts, Rd1 for one inclusion and Rd2 for the other, as Badiou's sketch says.

The separation argument contains a slip. To show that every element of
`R♀(μ₁)` satisfying `A` is in the separation name `μ₂`, Badiou takes `R♀(μ₃)`
in `R♀(μ₁)` and says that "apart from R♀(μ₃) ∈ R♀(μ₁), one can infer that
μ₃ ∈ Sna(μ₁)" (p. 470), the names figuring in `μ₁`. One cannot: names are not
determined by their referents (`Name.sna_slip`). What one can infer is that
`R♀(μ₃) = R♀(μ₅)` for some `μ₅ ∈ Sna(μ₁)` paired in `μ₁` with a condition of
`♀` (`Name.exists_sna_of_mem_ref`), and the argument goes through with `μ₅`.
The library proves separation in `S(♀)` in full (its `sepExt`).

## 9. Cohen's conditions and the collapse (§§4–5, Appendices 9–10)

Badiou's conditions for the errancy of excess are finite sets of triplets
`<α,n,x>` (`α ∈ δ`, `n ∈ ω₀`, `x ∈ {0,1}`) never containing both `<α,n,0>` and
`<α,n,1>` (p. 420). We formalize exactly these (`TCond`, for any set of
"keys" `⟨α,n⟩`), with domination as inclusion, and check his incompatibility
criterion: "two conditions are incompatible if one contains a triplet
`<α,n,0>` and the other a triplet `<α,n,1>`" (p. 477; `TCond.incompatible_iff`).

**Appendix 9.** The parts `γ(♀) = {n / {<γ,n,1>} ∈ ♀}` (p. 422) of `ω₀`:
`D_γ` (p. 471) and `D_{γ₁γ₂}` (p. 472) are dominations, by adding a fresh
whole number as Badiou says ("it suffices, for example, to take an n which
does not figure in any of the triplets"), so every `γ(♀)` is non-empty and
distinct `γ` give distinct parts (`TCond.part_nonempty`, `TCond.part_ne`).
From the outside (where `δ` is denumerable, like the whole of `S`), a generic
part over any denumerable family of dominations yields `δ` distinct non-empty
parts (`TCond.exists_generic_parts`). Confirmed. One small textual
inconsistency, not formalized: on p. 420 Badiou glosses `<α,n,0> ∈ ♀` as "α is
paired with n", while the definition of `γ(♀)` on p. 422 and Appendix 9 use the
mark 1 for pairing.

**Appendix 10.** With "the supplementary rule" (`<n,α,1>` and `<n,β,1>` never
together for `β ≠ α`, p. 424), the two families of Appendix 10 are dominations
(the first needs `δ` infinite) and a generic part defines "a function of ω₀ on
δ" (p. 474; `CCond.exists_generic_onto`). Confirmed, including the step "the
conditions {<n,α,1>} and {<n,β,1>} are incompatible if α ≠ β, and there cannot
be two incompatible conditions in ♀" (`CCond.fRel_functional`).

## 10. Appendix 11: the antichain criterion (pp. 474–476)

Badiou's claim: if a cardinal `δ > ω₀` of `S` is absented in `S(♀)`, then `S`
contains an antichain of conditions of cardinality greater than `ω₀`. His
proof takes a name of the function `f` of a smaller ordinal `α` onto `δ`,
forced to be such by `π₁`, and the sets `©(βγ)` of conditions dominating `π₁`
that force `f(β) = γ`. He shows two things: for each `γ` there is *some* `β`
with `©(βγ)` non-empty, and for one and the same `β`, conditions of `©(βγ₁)` and
`©(βγ₂)` are incompatible when `γ₁ ≠ γ₂` (p. 475). The second is right; inside
the library it is `Subject.same_argument_incompatible`. Then he concludes:
"we have constructed in S ... sets of conditions ©(βγ) such that none of them
are empty, and each of them solely contains conditions which are
incompatible with the conditions contained by each of the others" (p. 476).

That does not follow, and it is false. Not all `©(βγ)` are non-empty (only one
per `γ`), and conditions in `©(β₁γ₁)` and `©(β₂γ₂)` for `β₁ ≠ β₂` can be
compatible. It happens in the very forcing of Appendix 10, where `δ` *is*
absented: `{<0,γ₁,1>}` forces `f(0) = γ₁`, `{<1,γ₂,1>}` forces `f(1) = γ₂`, and
the two are compatible (`CCond.appendix11_gap`).

The conclusion survives by counting. Group the `γ` by a chosen `β` with
`©(βγ)` non-empty; within a group, picking one condition per `γ` gives an
antichain. If every antichain has at most `κ` elements, then `|δ| ≤ |α|·κ`
(`card_le_mul_of_cover`). With `κ = ω₀` and `|α| < |δ|`, `ω₀ < |δ|`, this is
impossible (`not_cover_of_countable_antichains`). So denumerable antichains
do maintain the cardinals above `ω₀`; inside the library the corresponding
theorem is the chain-condition preservation of cardinals
(`Subject.maintained_of_antichains`). Badiou's stronger wording, an antichain
of cardinality `δ` itself, is in fact also true (for regular `δ` by the same
counting; for singular `δ` by the Erdős–Tarski theorem that the least
`κ` with no antichain of size `κ` is regular), but neither is what his
construction gives, and neither is formalized here.

## 11. Appendix 12: every antichain is denumerable (pp. 477–479)

Badiou's proof that Cohen's conditions have no uncountable antichain is not
the textbook one (which uses the Δ-system lemma, as the library does). He
partitions an antichain by the length of its conditions, fixes a condition
`π` of length `p+1`, sorts the others by which triplet of `π` they contradict,
notes that all the conditions of one piece contain "the same triplet" and
that "they cannot be so [incompatible] due to their common element", removes
it, and descends to length `p` (p. 478), ending at singletons. This is a
correct proof, and we formalized it as written (in direct rather than
contradiction form): every antichain of triplet conditions is denumerable,
whatever the set of keys (`TCond.antichain_countable`). The library's own
version, `Subject.cohen_ccc`, gives the internal statement and yields
"with such a set of conditions, the cardinals are all maintained" (p. 426;
`Subject.cohen_maintains_cardinals`).

Badiou also answers "does only one antichain of the cardinality ω₀ exist?"
with an example: `π₀ = {γ₀}`, `π_n = {γ̄₀, …, γ̄_{n−1}, γ_n}`, "where `γ_n` is an
indeterminate triplet compatible with `γ̄₀, …, γ̄_{n−1}`" (p. 479). Compatibility
is not enough: `γ₁ = γ̄₀` is compatible with `γ̄₀`, and then `π₂` would contain
`γ̄₀` and `γ̄₁ = γ₀`, which no condition does (`TCond.printed_antichain_slip`).
With fresh triplets the construction works (`TCond.exists_infinite_antichain`).

## 12. What it means

1. **The ontological schema of the subject stands.** Badiou's claim that
   ontology can think "the type of being to which the fundamental law of the
   subject corresponds" (p. 410) rests on the fundamental law, the
   definability of forcing, the quasi-completeness of `S(♀)` and the
   independence of CH. All of these are theorems, in his formulations, over
   a model more general than his.
2. **The verdict of a truth is not tied to one term.** Badiou's third case
   (pp. 414, 416) and his account of the "undecidable" outcome (p. 407) both
   make a statement's fate in `S(♀)` depend on whether a particular forcing
   condition belongs to the generic part. Mathematically the fate of a
   statement depends on which of the conditions deciding it the generic part
   meets, and it always meets one: they form a domination. A generic truth is
   complete. This sharpens Badiou's own definition of the subject as "that
   which decides an undecidable from the standpoint of an indiscernible"
   (p. 407): the decision is guaranteed, and it can be reached through many
   mutually incompatible terms.
3. **A truth can change what is true in the situation; it cannot change what
   ontology proves.** Meditation 35's "it is not possible to modify the
   established veracity of a statement" is false for veracity in the situation
   (CH, the cardinality of `δ`) and true for theorems. Badiou's own doctrine of
   disqualification (p. 408) and the absenting of cardinals (p. 424) require
   the first; the principle of inexistents (p. 409) is the correct limit on
   it: what a truth can do is make true a positive statement or falsify a
   qualification, never make a non-existence appear that was not already
   there.
4. **Negation.** Badiou's modal reading of the negation clause (p. 415) is
   right for strong forcing, which is what his Appendix 7 relation is, and
   vanishes for the density-closed forcing that the truth lemma is usually
   proved for: there `¬¬A` and `A` are forced by the same conditions. The
   subject of *Being and Event* decides within a classical universe; the
   non-classical negation of *Logics of Worlds* is a genuinely new element of
   the later book, not something already present in forcing.
5. **The calculations in the appendices are mostly sound, with local slips.**
   Appendices 8 (transitivity, countability, union), 9, 10 and 12 check out;
   Appendix 12's induction on length is an elegant correct proof. Appendix 7's
   recapitulated definition and Appendix 11's construction need repairs, and
   both repairs are small: read the case split of p. 465 as a disjunction, and
   replace the global antichain of p. 476 by a count over `β`.

## Proposed findings for `paper.md` (numbers after 40; the editor decides)

* **41. The fundamental law of the subject is a theorem** (pp. 410–412), in
  both of Badiou's forms (truth lemma; forcing ↔ veracity in every extension
  through `π`, for denumerable `S`), with definability, the negation clause,
  the consistency arguments, "theorem or undecidable" and CH independence
  (`Subject.lean`, on the vendored library).
* **42. The third of the three cases is false as printed** (pp. 414, 416): a
  formula forced by `π` can be veridical where `π ∉ ♀`. Correct form: forceable
  but not forced by `∅` iff veridical in some extensions and not in others.
* **43. Meditation 35, §5a**: "it is not possible to modify the established
  veracity of a statement" is false for veracity in `S` (CH) and true for
  theorems; the outcome "nothing forces it in the truth" is impossible for a
  generic truth.
* **44. Appendix 7**: the recapitulated definition of `μ₁ ⊂ μ₂` (p. 465)
  breaks the fundamental equivalence; Badiou's proof (p. 466) uses the
  disjunctive relation, for which it is correct; even so `∅` does not force
  `μ = μ` (strong forcing).
* **45. Appendix 11**: the sets `©(βγ)` are incompatible only for the same
  `β`, and compatible across `β` in the collapse of Appendix 10; the criterion
  holds by counting.
* **46. Appendix 12** is a correct proof of the countable chain condition by
  induction on length; its infinite-antichain example needs fresh triplets.
* **47. Negation is not modal for density-closed forcing**: `¬¬A` is forced
  exactly where `A` is (p. 415).
* Remarks (no finding): Appendix 8's separation step "μ₃ ∈ Sna(μ₁)"; p. 420's
  reversed reading of the marks; the principle of inexistents (p. 409) and
  the maintenance of cardinals (p. 426) confirmed.

## Open

* Cohen's theorem for an arbitrary cardinal `δ` of `S` inside the library: done,
  see `paper/notes/forcing-cohen-any-cardinal.md` (the library has `δ = ω₂` as
  the special case).
* "The ordinals of S(♀) are the same as those of S" (p. 475): done, see
  `paper/notes/forcing-ordinals.md` (`Ordinals.lean`). The library had only that
  ordinals of `S` stay ordinals; the converse needed a rank argument.
* Meditations 27–29 (the constructible universe) claim by claim: the library
  supplies `L ⊨ ZFC + CH`, but Badiou's own statements there are not yet
  checked one by one.
