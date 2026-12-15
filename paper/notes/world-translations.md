*Folded into paper.md, Section 15.7 (Findings 66–70), with edits to Sections 2.2, 11.7, 15.5, 17.1, 19.1 and Appendix A (2026-12-15).*

# Note for the editor: what travels from world to world

Files: `LogicsOfWorlds/WorldProtocol.lean`, `WorldTranslation.lean`,
`WorldTranslationExamples.lean` and `BookI/TranslationPoints.lean`, about 1,150
lines. They compile with no `sorry`, and every theorem below depends only on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
ROADMAP Findings 59 to 63; proposed paper Findings 66 to 70, as a new
Section 15.7 after the postulate split (details in Section 11 of this note).

## 0. The short version

Section 15.5 (Findings 59 and 60) asked what happens to a *truth* when the
world changes, and answered with points: every point of the old world can be
carried to the new one, and whether a body of the new world can *treat* it
depends on the new logic alone. This note asks the matching question about
*statements*. A truth that has arrived in a new world meets new objects, and
the protocol of evaluation of pp. 176 to 182 says what is true of an object. So
what does the carried truth say about the objects of the world it has arrived
in?

In one paragraph: it says the same thing as the old truth says of the
translated objects for everything built from predicates by "and", "or" and
"there exists" (which I call *geometric*); it can only gain on a statement that
also uses "for all", or "implies" and "not" with a geometric hypothesis
(*positive*); and nothing is guaranteed for denials, double denials and "for
all" over infinite objects, with small counterexamples for each. A translation
keeps the whole logic of every object exactly when it is an *open map* of
locales (a complete Heyting homomorphism), and every translation out of a
classical world is one. On the way I found that Badiou's protocol of evaluation
does not need the postulate of materialism at all: the logic of a world is the
same with or without it.

Read with Badiou: the *invariants* (taken as geometric statements, which is my
reading) cross every change of world, while the *present* (being treatable) and
the negative and infinite universal content are decided by the new logic. This
refines the verdict of paper Finding 60 on p. 66.

## 1. What Badiou says

**Eternity, invariants, worlds** (Book I and the notes). On resurrection:
"every truth is eternal; of no truth can it be said, under the pretext that its
historical world has disintegrated, that it is lost forever. That which
suspends the consequences of a truth cannot simply amount to a change in the
rules of appearing. An act is needed, of denial or occultation" (p. 66). The
schema of figures and destinations "is thus a circulation of the present, which
is to say an empirical historicization of the eternity of truths" (p. 67). In
politics, resurrection "brings to light the egalitarian invariants of every
sequence, what some time ago I called, in De l'idéologie (Maspero, 1976),
communist invariants" (p. 76). In the notes, the figure of the state
revolutionary rests on "subjective invariants (constituted here by the
conjunction of four predicates: equality, confidence, will and terror)", which
"seems directly to contradict the nominalist discontinuity of modes"; a careful
reading, he says, shows that it does not, and the invariants "emerge
intelligibly on the background of the anthropological theory of modes"
(p. 521). And against the worry that the irreducible multiplicity of worlds
threatens the eternity of truths: "what secures the eternity of truths is
precisely the fact that they result from a singular process, in a world
disjoined from every other" (p. 520).

The text defines neither an invariant nor a map from one world to another. The
earlier note (`book1-resurrection-and-political-trace.md`, Section 2) supplied
the second; this note supplies the first, as a reading.

**Logic** (Book II). Dependence is `p ⇒ q = Σ{t | p ∩ t ≤ q}` (p. 171); if
`p ≤ q` then `p ⇒ q = M`, and conversely, "the implication that leads from
'Socrates is a man' to 'Socrates is mortal' is absolutely true" (p. 172). The
connectives and quantifiers are given by "the operations ∩ and Σ (for example)
to give a value to 'and' or to 'there exists'", with "the operator Π (the global
union, or counter-envelope)" for "for all" (p. 181), and for nested
quantifiers, "you need to be very careful! ... But it can be done" (p. 182).
The aim is "to bring formal logic back to its true essence: a transcendental
algebra" (p. 182).

## 2. Three choices that are mine

1. **A change of world is a frame homomorphism `g : T₂ → T₁`** from the new
   transcendental to the old one (the choice of `Resurrection.lean`). It reads
   each new degree as an old degree. Points go forward, `x ↦ x ∘ g` (`carry`);
   objects and statements go back, as in every topos: an object `(A, Id)` of the
   new world is read in the old one as `(A, g ∘ Id)` (`Appearing.translate`).
   This is, as I understand it, Fourman and Scott's change of base of `Ω`-sets,
   whose sheafification is the inverse image of the locale map; I do not prove
   that in Lean.
2. **Two ways to ask what a truth says of a statement in the new world.**
   Reading (i), *evaluate in the new world*: the new logic gives the statement
   `φ` the degree `‖φ‖` in `T₂`, and the old truth reads it through `g`.
   Reading (ii), *bring the data over*: translate the object and the degrees of
   its predicates through `g`, evaluate `φ` there with the old logic, getting
   `‖φ‖'` in `T₁`. The theorems compare `g ‖φ‖` with `‖φ‖'`. The two readings
   differ exactly where the new and the old logic compute differently.
3. **An invariant is a geometric statement**: built from atomic predicates by
   "and", "or" and "there exists". I take "the conjunction of four predicates"
   (p. 521) as the model case. This is an interpretation. The text gives no
   definition, and I have not proved that only geometric statements are carried
   by every translation (Section 10).

All of this is conditional on there being maps between worlds at all. If worlds
are "disjoined" in the strong sense of p. 520, there is nothing to translate
and the note has nothing to say; it studies the case in which the
"circulation" of p. 67 has a formal meaning.

## 3. The theorem, in plain terms (ROADMAP 60, paper 67)

Fix a frame homomorphism `g`, an object `(A, Id)` of the new world, and an
interpretation `ρ` of the predicate symbols (the degree `ρ(R)(a)` of `R` at the
elements `a`). `evalR` is Badiou's protocol with the existence `E` of the tuple
written in: the table of Section 2 of `formulas.md`, but with the degrees of the
predicates given directly on the elements. Translate the object and read the
predicates through `g`.

| statement | relation of the two readings | Lean |
|---|---|---|
| atomic, "and", "or", "there exists" (*geometric*) | equal: `‖φ‖' = g ‖φ‖` | `evalR_translate_of_geom` |
| also "for all"; "implies" or "not" with a geometric hypothesis (*positive*) | `g ‖φ‖ ≤ ‖φ‖'` | `le_evalR_translate_of_pos` |
| "not", "not not", infinite "for all", "implies" with a non-geometric hypothesis | no relation in general | Section 5 |

(The standard name for the first class is *coherent* formulas, the finitary part
of *geometric* logic; I say geometric, as the Lean name `IsGeom` does.)

In the topos, for an object with predicates given as subobjects, the same two
statements are `force_translate_of_geom` and `le_force_translate_of_pos`
(`sentence_translate_of_geom` for sentences), by `translateInterp`.

Consequences:

* **Dependences between geometric statements travel** (`dependence_carried`):
  if `φ ≤ ψ` in the new object, then the same holds in the translated one. This
  is p. 171's `p ⇒ q = M` carried across.
* **Absolutely true positive sentences stay absolutely true**
  (`sentence_carried_of_pos`). "All `A` are `B`", for geometric `A` and `B`, is
  among them: Badiou's man and mortals (p. 172) survive any translation.
* **Translation is functorial** on objects (`translate_id`, `translate_comp`), so
  a chain of changes of world composes.

The translated object need not obey the postulate of materialism. For
example, a two-element set with distinct, fully existing elements, read through
the unique `g : {µ, M} → T₁`, is the constant object over `T₁`; for any degree
`p` strictly between `µ` and `M` the pair "`a` over `p`, nothing elsewhere" is
an atom of it, and no element has that atom (checked by hand, not in Lean).
This is the reason `WorldProtocol.lean` was needed, and it is the subject of
the next section.

## 4. The protocol needs no postulate (`WorldProtocol.lean`; ROADMAP 59, paper 66)

`WorldFormulas.lean` proved that Badiou's protocol computes the topos value of a
first-order formula for objects that obey the postulate of materialism. The
postulate was used in two places, the "there exists" step and the "for all"
step, where the topos quantifies over *all sections* of the sheaf of atoms and
the protocol only over *elements*: to bridge the two, every section had to be
the atom of an element.

For the translated objects that is false, so I removed the hypothesis. For any
function of appearing, every atom `α` is the join of the real atoms localized to
its own degrees: `α(x) = Σ_a (α(a) ∩ Id(a, x))` (`isAtom_apply_eq_iSup`), the
localization of `α` at `α(a)` equals that of the real atom of `a`
(`res_atom_eq`), and a truth map respects localization (`TruthMap.val_res`). So a
section that is not an element's atom is covered by sections that are, and the
quantifier steps give the same values (`force_cons_inf` is the local agreement).
The conclusion is `force_eltTuple'` (`force I φ (eltTuple w) = eval I φ w` for
*every* `Appearing`) and `sentence_val'`. No theorem of the translation files
assumes the postulate, for the old object or for the new one.

What this means for Badiou: the *logic* of a world does not depend on the
postulate. What the postulate buys is that every section is an element, which
matters for relations between objects (Finding 42 of the ROADMAP) and for
points, not for the truth of a statement about the elements. This fits his
remark in the Kronecker note that "the universe (the topos, in effect) of sets
indexed with no regard for the postulate of materialism" is isomorphic to "the
universe (the topos) of the sets indexed with the postulate" (p. 548); ROADMAP
Finding 24 checks that statement for the topos, and this section checks it for
the logic. It is Fourman and Scott's `Ω`-set semantics in the library's
packaging, so it should be reported as a sharpening of ROADMAP Finding 24 and
Finding 40, not as a discovery about `Ω`-sets.

## 5. What does not travel (`WorldTranslationExamples.lean`; ROADMAP 61, paper 68)

Two small translations, and a remark on implication, show that nothing more can
be said.

**A chain into a classical world** (`chainHom : {0 < m < M} → Set Bool`, with
`m ↦ {true}`). In the chain, a proposition `R` of degree `m` has the reverse `0`:
"not `R`" holds nowhere. After translation, `R` holds at `true` and "not `R`"
holds at `false`. So "not" *gains* (`neg_not_kept`, a strict inequality): the
classical world has a place where `R` fails, and the chain did not. And "not
not `R`" is absolutely true in the chain (the reverse of `0` is `M`) but holds
only at `true` after translation (`double_neg_truth_lost`): a statement that was
absolutely true is no longer. A double negation is not positive, and here the
inequality of the positive case is reversed: `‖φ‖' < g ‖φ‖`.

**An infinite chain into the two-valued world** (`finiteHom : ℕ∞ᵒᵈ → Prop`,
`x ↦ (x ≠ µ)`). The chain is `... < 2 < 1 < 0` with a least element at infinity;
`finiteHom` sends every finite degree to "true" and infinity to "false". This
map is a *point* of the chain (a surjective homomorphism onto `{0, 1}`), so it
is a truth in the sense of Book VI. Take the countable object with all elements
fully existing and fully distinct, and the predicate "`n` is large" with degree
`n`. Then "every `n` is large" has the value `µ` in the chain: the meet of the
degrees `n` is the point at infinity (`forall_not_kept`). Read through the
point, every instance is true, and the universal statement has the value `M`.
This is the usual fact that a stalk functor does not commute with `∀` over an
infinite object; here it says that a truth, in Book VI's sense, affirms every
instance and not the universal statement. Book VI defines a point as a function
preserving `∩` and `Σ` only (p. 438), and that is exactly what makes it a model
of the geometric fragment and no more.

**"Implies".** The statement "`R` implies `S`" (both atomic, so with a geometric
hypothesis, hence positive) is carried one way for any `g`, and with equality
iff `g(a ⇨ b) = g a ⇨ g b` (`PreservesLogic.map_himp`).

## 6. Which translations are perfect (`WorldTranslation.lean`; ROADMAP 62, paper 69)

`g` keeps the whole logic (`PreservesLogic g`): for every object of every world
over `T₂`, every interpretation of the predicates and every formula, the
translated value is `g` of the old one. This holds *exactly* when `g` is a
complete Heyting homomorphism, that is, when it also preserves dependence `⇨`
and arbitrary meets (`preservesLogic_iff`; `evalR_translate_of_completeHeyting`
is the easy direction). The hard direction uses two witnesses:

* the formula "`R` implies `S`" on the one-element object forces
  `g(a ⇨ b) = g a ⇨ g b` (`PreservesLogic.map_himp`);
* "for all `x`, `R(x)`" on the object `discreteFull T₂ ι` (elements `ι`, all
  fully existing, distinct elements fully distinct), with `R(i)` of degree `x_i`,
  forces `g(⨅ x_i) = ⨅ g(x_i)` (`PreservesLogic.map_iInf`).

A complete Heyting homomorphism is, by the standard definition, the frame
homomorphism of an *open* map of locales (nLab, "open morphism": a locale map is
open iff `f*` preserves arbitrary meets and Heyting implication, equivalently
`f*` has a left adjoint satisfying Frobenius reciprocity). I cite that
equivalence and do not formalize it. So the classification is: a change of
world loses nothing precisely when it is an open map.

**Out of a classical world nothing is lost** (`isCompleteHeyting_of_boolean`).
If the new transcendental `T₂` is a complete Boolean algebra, every frame
homomorphism out of it is complete Heyting: a homomorphism preserves
complements, and `a ⇨ b` is `¬a ∪ b`; "for all" is "not, for some, not". So the
losses of Section 5 need a non-classical world (the chain is not Boolean), and
a classical world can be read in any other without loss. In particular, a bare
set (the world with the two-element transcendental, whose logic is
two-valued) can be read in every world without loss (an instance of the same
theorem, not stated separately in Lean).

## 7. The truth and its stalks (`BookI/TranslationPoints.lean`; ROADMAP 63, paper 70)

Let `x` be a point of the old transcendental `T₁` and `carry g x = x ∘ g` its
image in the new world.

* **What a point sees of an object** (`Stalk W y`): the elements that exist at
  `y` (`y` affirms `E a`), identified when `y` affirms `Id(a, b)`.
* **The stalk lemma** (`stalk_translate`): the stalk of the *translated* object
  at the old truth `x` is the stalk of the *new* object at the carried truth.
  It holds by definition, `carry g x` being composition with `g`. Equally,
  `identified_iff`.
* **The carried truth decides the geometric statements as the old truth decides
  their translations** (`stalk_geom`):
  `(carry g x).φ (‖φ‖) ↔ x.φ (‖φ‖')` for geometric `φ`, and the implication from
  left to right for positive `φ` (`stalk_pos`). These are
  `evalR_translate_of_geom` and `le_evalR_translate_of_pos`, read at a point:
  `(carry g x).φ q` unfolds to `x.φ (g q)`, and a point is monotone.
* **The invariants travel, the present does not**
  (`invariants_travel_but_not_the_present`). Along the translation of the
  two-place world `Opens Bool` into the three-place world `Opens (Fin 3)` of
  `Resurrection.lean`, for *every* object of the three-place world and every
  geometric statement about it, the carried truth decides exactly as the old
  truth decides the translation; and `no_resurrection_into_three_places` still
  holds: no body of the three-place world can treat the carried truth.

That last theorem is the conjunction of two facts already proved separately; it
is stated because it puts the two halves of p. 66 next to each other.

## 8. Claim by claim

| Badiou | Verdict | Where |
|---|---|---|
| "every truth is eternal" (p. 66), as "no truth is lost" | Holds for points (paper Finding 59) and, new, for the geometric statements a truth decides: they cross every translation unchanged. Fails for treatability and for negative and infinite universal content. | `stalk_geom`, `invariants_travel_but_not_the_present` |
| "cannot simply amount to a change in the rules of appearing" (p. 66) | Still false for the *present*, by the three-place world. But what the change of rules cannot suspend is the *invariants*, which travel; so the claim holds for them. | paper Finding 60; `invariants_travel_but_not_the_present` |
| "egalitarian invariants of every sequence" (p. 76) | On my reading (geometric statements), invariants cross every change of world. The reading is mine. | `stalk_geom` |
| "the conjunction of four predicates" (p. 521) | A conjunction of predicates asserted of the elements is the model case of a geometric statement. If an invariant also had a negative clause (what it forbids), that clause would not be guaranteed to travel. | `evalR_translate_of_geom`; `neg_not_kept` |
| the dependence `p ⇒ q` is `M` iff `p ≤ q` (pp. 171 to 172) | Carried between geometric statements; absolutely true positive sentences stay so. | `dependence_carried`, `sentence_carried_of_pos` |
| "it can be done" for `(∀x)(∃y)(∀z)ℜ` (p. 182) | Checks out (Finding 40), and for every object, with no postulate. | `force_eltTuple'` |
| the universes of sets indexed with and without the postulate are isomorphic (the Kronecker note, p. 548) | Holds for the topos (ROADMAP Finding 24) and, new, for the logic: the protocol does not need the postulate. | `force_eltTuple'`, ROADMAP Finding 24 |
| "in a world disjoined from every other" (p. 520) | If the worlds are disjoined there is nothing to translate. Everything above assumes maps between worlds. | Section 2 |

## 9. What it means

**Affirmations travel, denials do not.** A world with more places has more
ways for a predicate to fail, so a denial can gain content (`neg_not_kept`),
and a double denial can lose it (`double_neg_truth_lost`). This follows from
Badiou's own definition of the reverse (p. 168, `¬p = Σ{q | p ∩ q = µ}`): the
reverse of a degree depends on all the degrees there are, so it is
world-relative, and he says of double negation that "the reverse of the reverse
of a degree of appearance is not necessarily identical to that degree"
(p. 107). An invariant that only *asserts* (equality, confidence, will, terror,
as predicates) is portable, and one that asserts by *excluding* is not. I do not
claim that Badiou's political invariants are of one kind or the other; the point
is that the model draws the line there.

**The loss is an intuitionistic phenomenon.** If the new world is classical,
every translation out of it is open and loses nothing (Section 6). The only way
to lose a truth by a change of logic is for the new world's logic to be
non-Boolean.

**Points are geometric models.** `forall_not_kept` is a point that affirms every
instance and not the universal statement. This is not a defect of the example
but of the notion: Book VI's definition of a point (p. 438) preserves `∩` and `Σ`
only, which makes a point a model of the geometric fragment, and it cannot be
asked to decide an infinite "for all" the way the world's own logic does.

**A refinement of the verdict on p. 66.** In paper Finding 60 the claim fails because
the change of logic empties the present. The correct summary is now two-sided:
the consequences that a change of logic can suspend are the *present* and the
negative and universal content; the invariants, as geometric content, cannot be
suspended. The sense in which Badiou is right ("no truth is lost") is the sense
in which the invariants travel; the sense in which he is wrong ("only an act
suspends the consequences") is the sense in which the present is lost. The word
"act" is still outside the model (Finding 60's last sentences).

## 10. Limits and what is not done

* **The reading of "invariant" as geometric is mine.** I proved that geometric
  statements are carried by every translation and gave counterexamples to
  "not", "not not" and infinite "for all". I did not prove the converse, that a
  statement carried by every translation is equivalent to a geometric one.
* **Single-sorted.** The formulas have one object; the many-sorted version
  (`WorldSorts.lean`) should go through the same way and was not done.
* **No functor on arrows.** `translate` acts on objects (and on formulas); that
  it extends to a functor `World T₂ ⥤ World T₁` agreeing with the inverse image
  of sheaves is cited (Fourman and Scott), not proved.
* **Open maps.** The identification of complete Heyting homomorphisms with open
  locale maps is the standard definition, cited from nLab. The example of
  restriction to a region `a ↦ a ∩ p`, which is a standard complete Heyting
  homomorphism, is not formalized (no frame structure on `Set.Iic p` in the
  Mathlib version used).
* **Nothing about acts, subjects or ethics.** No real example (Spartacus,
  Archimedes) is modelled; the translations are abstract.
* **Direction.** Everything is stated for a homomorphism from the *new*
  transcendental to the *old* one. A frame homomorphism the other way,
  `T₁ → T₂`, would carry old objects to the new world and new points back to
  the old one; I consider only one direction.

## 11. Suggested edits to `paper.md`

1. New **Section 15.7, "What travels from world to world" (Findings 66 to 70)**,
   after 15.6, with Sections 2 to 7 of this note in order: the two readings,
   the table of Section 3, the counterexamples, the open-map classification, and
   the stalk lemma with `invariants_travel_but_not_the_present`.
2. **Section 11.7** (formulas): one paragraph and a pointer to Finding 66 (the
   protocol needs no postulate), and a sentence in the postulate discussion
   (paper Section 10 and the interpretive-choices table in paper Section 17) that the logic
   does not depend on it.
3. **Section 15.5**: after Finding 60, a sentence "(Refined by Finding 70: the
   invariants travel, only the present is suspended.)", and in Finding 59 that
   "eternity is cheap" now includes the geometric content of a truth.
4. **Section 19.1**, item 6 (resurrection residuals): the "family of worlds
   for the egalitarian invariants of p. 76" is answered in part by the reading
   of an invariant as a geometric statement; add the converse (are geometric
   statements the only carried ones?) and the many-sorted and functorial
   versions as open problems.
5. **Appendix A**: rows for `WorldProtocol.lean`, `WorldTranslation.lean`,
   `WorldTranslationExamples.lean` and `BookI/TranslationPoints.lean`.
6. **Findings table**: 66 to 70, as below. ROADMAP numbers 59 to 63.

### Proposed findings (paper numbers; ROADMAP numbers in brackets)

* **66 [59]. Badiou's protocol of evaluation needs no postulate of
  materialism** (pp. 181 to 182, 548). For every object, `force_eltTuple'`,
  `sentence_val'`. The logic does not depend on the postulate; sections being
  elements matters only for relations and points. Sharpens ROADMAP Finding 24 and
  Finding 40.
* **67 [60]. Geometric statements travel along every change of world, positive
  ones can only gain** (pp. 66, 171 to 172). `evalR_translate_of_geom`,
  `le_evalR_translate_of_pos`, `dependence_carried`, `sentence_carried_of_pos`.
* **68 [61]. Denials, double denials and infinite "for all" do not travel.**
  `neg_not_kept`, `double_neg_truth_lost`, `forall_not_kept`.
* **69 [62]. A translation keeps the whole logic exactly when it is an open map
  of locales, and every translation out of a classical world is one.**
  `preservesLogic_iff`, `isCompleteHeyting_of_boolean`.
* **70 [63]. The invariants travel, the present does not** (pp. 65 to 67, 76,
  520 to 521). `stalk_geom`, `stalk_pos`, `stalk_translate`,
  `invariants_travel_but_not_the_present`. Refines Findings 59 and 60. The
  reading of "invariant" is mine.
