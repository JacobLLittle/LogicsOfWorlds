*Folded into paper.md, Section 15.6 (Findings 61–65), with edits to Sections 2.2, 16.5, 17.1, 19.1 and Appendix A (2026-12-15).*

# The postulate of materialism split in two, and what Book I needs of each half (Logics of Worlds pp. 250 to 251, 534 to 535), tested against Veilahti

*Note for the paper (not yet folded in). Lean file: `LogicsOfWorlds/BookI/PostulateSplit.lean`. It
closes the last open item of ROADMAP Milestone 10 ("Re-test the present under Veilahti's split of the
postulate") and the stretch item "Split the postulate into Veilahti's two halves", and it answers
paper Section 19.1, items 1 and 4. ROADMAP Findings 54 to 58; the paper's editor decides the paper
numbers (the next free one is 61). Page numbers are the printed pages of the Logics of Worlds PDF,
and every quotation of Badiou was checked against its text. Every declaration depends only on
`propext`, `Classical.choice` and `Quot.sound`, and the build has no warnings from the new file.*

**In one paragraph.** Veilahti splits the postulate into a *weak* half (the world is a Grothendieck
topos over the sets) and an *atomistic* half (the subobjects of `1` generate it, so it is localic).
Both are properties of the category of worlds, and in Badiou's own format, sets indexed by a frame,
both hold automatically; the format is the strong postulate. So Book I cannot be tested against
Veilahti's split from inside the library, and I say why. What can be tested is the postulate "every
atom is real" itself, which has two halves at the level of objects that Badiou's text separates
(p. 251 against pp. 534 to 535): *existence* (some element prescribes the atom) and *uniqueness* (at
most one does). Book I needs uniqueness at exactly one place, the trace. With existence alone, the
body treats a point exactly when the point is treatable *and* the trace has no clone in its body
(`treats_iff_of_materialist`). If "other than `ε`" is read as "prescribing another atom", which is
the repair the project has made everywhere else, uniqueness is not needed at all
(`treatsR_iff`). Without existence the body matters, in both directions. And the "no truth here"
results of Book I need almost nothing: only that the trace can be restricted to every degree.

## 1. What Veilahti says, and how much of it I could read

### 1.1 What the reader reported

I could not download the paper: arXiv is not reachable from the sandbox. I read it through a fetch
tool that answers questions about a page with a small summarizing model. That tool returns
paraphrases, it reads only the first 100,000 of the 120,000 characters of the text, and it never
reached Sections 10 to 12 (the proof that the world of T-sets is the topos of sheaves on `T`, and the
Conclusion). **Everything in this section is a paraphrase from that reader, not a quotation, and the
two statements I disagree with (§1.2) may be its slips and not Veilahti's.** What it reported:

- The paper is "Alain Badiou's Mistake: Two Postulates of Dialectical Materialism", arXiv:1301.1203.
  Its twelve sections include "The Postulate of Materialism, or Two Postulates in Fact" (Section 7)
  and "T-sets Form a Topos: the True Scholium with Proof" (Section 11). The introduction says
  Badiou's mistake is mainly formal: he restricts topos theory to localic topoi and treats the
  postulate as a single condition.
- *Formalization (Section 3).* Atoms are defined as Badiou does; a real atom is `Id(x, ·)` for *some*
  element `x`, not a unique one; the postulate is that every atom is real; and a further notion, that
  the subobjects of `1` generate the topos, is said to be tacitly assumed by Badiou's idea that
  objects are unified only by their atomistic contents.
- *Theorem 4.3.* An object whose atoms are all real is a sheaf. The proof builds the presheaf from
  localization and uses the postulate to glue; uniqueness of the glued element is said to be easy.
- *The split (Section 7, Definition 9.1).* A topos is **weakly materialist** if its geometric morphism
  to the sets is *bounded*, which makes it a topos of sheaves `Shv(C, J)` on a site (a Grothendieck
  topos). It satisfies the **postulate of atomism** (called SG) if its subobjects of `1` generate it.
  It is **strongly materialist** if both hold, which makes it localic: `Shv(T, J)` for the external
  frame `T = γ_*Ω` of its global truth values. The two are hierarchical: atomism only makes sense on
  top of the weak half. Non-global "local points" (arrows `U → Ω`) are invisible to Badiou's
  atomistic view, which only sees `T` as a set of global points.
- *Which half is Badiou's.* Veilahti's follow-up (arXiv:2611.27280, "Bridging Badiou's Gaps", which
  cites the first paper as a 2026 revision of arXiv:1301.1203) is reported to say, in its Section 4.3,
  that a Grothendieck locale satisfying SG is what Badiou's postulate demands, and to call Badiou's
  points of truth an atomistic reading of the postulate. A 2013 blog summary (BADIOUMATHEMATICS,
  17 September) says the same: Badiou favors the strong atomistic postulate and neglects a weaker one
  that comes before it. So Badiou's postulate is the strong form, and the split is *strong = weak +
  atomism*.

### 1.2 Two reported statements that I could not reproduce

(a) *Section 7.1, as reported*: the weak postulate is "an elementary topos with a geometric morphism
to the sets" (and is called Grothendieck). Without *boundedness* this is too weak: Hyland's effective
topos has a geometric morphism to the sets (discrete objects against global sections) and is not a
Grothendieck topos (standard facts, from memory, not re-checked). The reported Definition 9.1 does say bounded, which is the standard
characterization (a topos is Grothendieck iff it has a bounded geometric morphism to the sets).

(b) *Proposition 7.7, as reported*: "the morphism is bounded iff SG holds". This is false as stated:
the topos `Sets^G` of `G`-sets for a nontrivial group `G` is Grothendieck, so bounded, and fails SG
(its only subobjects of `1` are `0` and `1`, and the two maps `id` and "multiply by `s ≠ e`" from the
free `G`-set to itself cannot be told apart by anything defined on those). The right statement is
that a Grothendieck topos satisfies SG iff it is localic, which is how the nLab defines localic
toposes and lists `Sets^G` as a non-localic example, and which agrees with Definitions 7.6 and 9.1 as
reported. So I take (a) and (b) to be slips of the summarizing reader or typos; the *substance* of the
split, Grothendieck against localic, is standard and right.

## 2. What Badiou says about the postulate

The definition, p. 250: "If a given atom, defined by the function a(x), is identical to a single atom
of the type a(x)—in other words, if there exists a single a ∈ A such that for every x ∈ A we have
α(x) = a(x) = Id(a, x)—we will say that the atom α(x) is real." Then: "this postulate says: every
atom is real", and an object is a couple `(A, Id)` "under the condition that … every atom of which A
is the support be real" (pp. 250 to 251). And on p. 251, right after:

> "It does not follow from this that two ontologically different elements a and b prescribe
> different atoms."

with the example of two typical anarchists who "prescribe the same atom". So the wording of p. 250
("a single `a`") and the remark of p. 251 disagree: the first reads as existence and uniqueness, the
second denies uniqueness. The paper's Finding 4 is exactly this, and Section 17.2 tests the literal
reading.

The note to Book III (III.1.5, p. 534) admits it: "the formal treatment of this definition … is not
completely rigorous", Françoise Badiou noticed "considerable wavering", and Guillaume Destivère
"spotted the 'mistake'". Badiou keeps the striking formulation anyway: "the mathematical uncertainty
had no consequences for the argument. The formal distortion—which basically replaces 'in biunivocal
correspondence to' with 'prescribed by', and 'isomorphic' with 'identical'—does not in fact carry
over into the consequences" (p. 534). Destivère's letter, which Badiou reproduces, says what the
repair would be: "you will be obliged to reinforce the axiom of materialism so as to place A in
bijection with the atomic components of (A, Id). This requires that we have a = b (in the ontological
sense) if and only if Ea = Eb = Id(a, b)" (pp. 534 to 535), that is, "the application that makes a
function Id(a, x) of A towards T correspond to an element a of A is a bijection of the multiple A on
the set of the atomic functions of the object" (p. 535).

So Badiou's own text already separates the two halves of "every atom is real": the map `a ↦ Id(a, ·)`
from `A` to its atoms is *onto* (existence, what he keeps) and *one-to-one* (uniqueness, what
Destivère asks for and what he declines to add). His claim that nothing depends on the difference is
a claim the library can test, and Book I is a good place to test it.

## 3. The translation: where Veilahti's split lives, and where the postulate's own split lives

**Veilahti's halves are both automatic in Badiou's format.** The world of T-sets is equivalent to the
topos of sheaves on `T` (`World.equivSheaf`, p. 295; Section 11 of the paper), and `Sh(T)` is localic
by construction: its subobjects of `1` are the elements of `T`. So both halves hold, for every `T`,
before any postulate is imposed. Atomism also holds in the most concrete form one could ask for:
arrows of the world are identified when they agree on atoms, so there are no arrows that atoms cannot
tell apart (`World.hom_ext_atoms`). Nothing in a frame-indexed object can fail atomism, because an
object *is* a set indexed by `T`, and an atom *is* a `T`-valued function. The atomistic half is not
something the postulate adds; it is the format, and a test of Book I "with and without atomism" would
need worlds the format cannot express.

What the format cannot express is easy to say. In `Sets^G` the subobject classifier is `{0, 1}` with
trivial action (a subobject of a `G`-set is an invariant subset), so the global truth values are the
two-valued algebra, exactly as in the sets. A `G`-set `X` seen through Badiou's format is the set
`X^G` of its fixed points; a free `G`-set has no atoms at all. The world has a point (the forgetful
functor to the sets) which the transcendental sees as the unique point of `2`, but the topos point has
`G` as its group of automorphisms, which a point `T → 2` cannot carry. (This is my computation, not
Veilahti's text, and it is argued, not formalized.) That is what Veilahti means by local points:
outside the format a world's points form a groupoid, not a set. Book I's whole theory of treating
points is a theory of global points, so this is what a non-atomistic Book I would have to change.

**The postulate's own two halves.** For an object `(A, Id)` let `S(A)` be the set of its atoms and
`a ↦ Id(a, ·)` the map `A → S(A)`.

| Half | Statement | Lean | In Veilahti's terms |
|---|---|---|---|
| Existence | the map is onto: every atom is prescribed by *some* element | `Materialist` | the weak half at the level of objects: the sheaf condition's gluing (what his Theorem 4.3 uses the postulate for); "materialization" |
| Uniqueness | the map is one-to-one: an atom is prescribed by *at most one* element | `Separated` | the atomistic half at the level of elements: an element is nothing over and above its atom ("objects are unified only by their atomistic contents") |
| Both | the map is a bijection | `StrictMaterialist` (`strictMaterialist_iff`) | a complete `T`-set in Fourman and Scott's sense; Destivère's reinforcement |

I want to be explicit about how far this translation goes. It is an analogy, chosen because it is the
cut where two things happen at once. (i) It is Badiou's own cut, in his own text (§2). (ii) It is the
cut where the *world* sees a difference: the paper's Section 11.2 shows that the category of objects
and relations is a Grothendieck topos under the strict reading (reading B2), is not one under the
existence reading, because the inexistent can be duplicated without a trace (B1,
`LitWorld.not_isGrothendieckTopos`), and is one again up to atoms (B3). So even Veilahti's weak half,
that the world *is* a Grothendieck topos, holds literally only if both halves of the postulate hold,
and holds after the quotient by "prescribes the same atom" if only existence does. What the analogy
does *not* claim is that separatedness is SG: SG is about arrows, holds in every world of the library,
and is not touched by clones; separatedness is about elements, and fails in Badiou's own examples.

**Existence has two uses.** Veilahti's proof of Theorem 4.3 builds a presheaf from localization and
then glues. Book I's proofs use existence in the same two ways, and the Lean file names them.
*Restriction* (`Localizes`): the localization `ε ⌠ p` of the trace to every degree is prescribed by
some element. *Gluing* (`Envelopes`): every part of the body has an envelope whose existence is the
supremum of the existences. Both follow from the postulate (`Materialist.localizes`,
`Materialist.envelopes`, the second by P.7).

## 4. What Lean checks

`BookI/PostulateSplit.lean`. Throughout, `ε` is the trace, `W.E ε = ⊤` (the event has happened), and
"treatable" is the condition of `Present.lean` on the transcendental and the point alone.

1. **The halves.** `Separated`, `strictMaterialist_iff : StrictMaterialist ↔ Materialist ∧
   Separated`. `NoClone W ε` says that every body element of maximal existence is `ε`: it is Badiou's
   formula 8 (p. 487) at the trace, which the paper's Finding 17 shows false in general. It is
   implied by `Separated`, and it is equivalent to the injectivity of `atomOf` *at `ε`*
   (`noClone_iff`): the elements that prescribe the trace's atom are the trace.
2. **Clones end every present, with no postulate.** A treated point forces `NoClone`
   (`noClone_of_treats`); hence a clone of the trace, an incorporated element of maximal existence,
   makes every point untreated (`not_treats_of_clone`). The reason is Badiou's own: a clone affirms
   every point, so it lies in every efficacious part, so its maximal existence passes to the envelope,
   which then prescribes the atom of `ε` and is no organ.
3. **Existence alone gives exactly one bit** (`treats_iff_of_materialist`): for a materialist
   object whose trace exists maximally, the body treats `φ` iff `φ` is treatable and `NoClone`. The
   strict case `treats_iff_of_strict` and the case of a separated object (`treats_iff_of_separated`)
   are special cases.
4. **Reading "other than `ε`" up to atoms removes uniqueness** (`efficaciousR`, `TreatsR`,
   `treatsR_iff`): with the efficacious part `{x ∈ body | x prescribes another atom than ε, φ(Ex)}`,
   the body treats `φ` iff `φ` is treatable, from existence alone, and more precisely from
   `Localizes ε` and `Envelopes ε` (`treatable_of_treatsR` needs only the first).
5. **The conditions for a truth under existence alone** (`organic_iff_of_materialist`,
   `active_iff_of_materialist`, `consequential_iff_of_materialist`): the world is organic iff the
   point is treatable and the trace has no clone; it is active iff some non-maximal degree affirms the
   point *or the trace has a clone*; it is consequential iff `T` has a degree strictly between `µ` and
   `M` *or the trace has a clone* (for a nontrivial `T`). Clones are fake bodies: they satisfy conditions 3 and 4 trivially
   and spoil condition 5. **The present of an event is either the set of treatable points or empty**
   (`present_eq_of_materialist`, `present_dichotomy`), and life is possible iff some point is treatable
   and the trace has no clone (`life_possible_iff_of_materialist`).
6. **Doubling.** `thicken W` gives every element a twin `(a, false)`, `(a, true)` that appears
   absolutely identical. It satisfies existence whenever `W` does (`thicken_materialist`), violates
   uniqueness (`thicken_not_separated`), and is isomorphic to `W` in the world
   (`thickenIso : X ≅ X.thicken` in `World T`, the isomorphism sending each element to its first
   copy). Over the three-element chain, the canonical object treats the point "at least 1" (it is
   treatable, and every strict body treats it), and its double treats nothing
   (`doubled_chain`, `not_treats_thicken`). **The notion of treating is not invariant under
   isomorphism of worlds**: the two objects are the same object of the world.
7. **Without existence the body matters, in both directions.** `truncated` has two elements, the
   trace and one element of degree `{0, 1}`, in the Boolean world `𝒫({0, 1, 2})`: it treats the point
   "contains 0" (`treated_not_treatable`), which no materialist body can treat
   (`Powerset3.not_treats`), so it is not materialist (`truncated_not_materialist`). `solo` has the
   trace alone in the three-element chain: the point "at least 1" is treatable, but not treated
   (`treatable_not_treated`), so `solo` is not materialist either (`solo_not_materialist`).
8. **The negative results need only restriction.** `treatable_of_treats_of_localizes`: if the trace can
   be restricted to every degree, a treated point is treatable. Hence `not_lives_of_localizes` and
   `classical_nobody_lives_of_localizes` (the latter weakens the strict postulate of
   `classical_nobody_lives`), and every "no truth in this world" result of `Present`, `Conditions` and
   `TruthWorlds`.
9. **Atomism by construction**: `World.hom_ext_atoms`, two relations that agree on atoms are the same
   arrow of the world.

## 5. Claim by claim

"Needs" is what the proof uses, as the Lean statements now record it.

| Book I result | Needs, as proved | After reading "other than `ε`" up to atoms |
|---|---|---|
| Mathemes, semantics of the trace and body, traces of art, science and love, the political trace (`Matheme`, `Semantics`, `Traces`, `PoliticalTrace`) | no postulate in any statement | the same |
| `exists_body_elem`: the body contains an element of every degree | restriction of the trace | the same |
| `treatable_of_treats` and every "no truth here" result (`classical_not_treats`, `Powerset3.not_treats`, `nobody_lives_of_three_coatoms`, `nobody_lives_of_no_coatom`, `classical_nobody_lives`) | restriction of the trace (stated as `treatable_of_treats_of_localizes`, `classical_not_treats_of_localizes`, `not_lives_of_localizes`, `classical_nobody_lives_of_localizes`; the others follow from the first in one line) | the same |
| `treats_of_treatable` | existence, and `NoClone` | existence (restriction and gluing) |
| `treats_iff_of_strict`, `present_eq`, `present_indep`, `canonical_treats_iff`, `Chain3.treats` | existence, and `NoClone` (this is `treats_iff_of_materialist`) | existence (`treatsR_iff`) |
| conditions 3, 4, 5: `consequential/active/organic_iff_of_strict` | existence, and `NoClone` | existence (follows by the same proofs; not restated) |
| `lives_iff_of_strict`, `life_possible_iff`, `finite_life_possible_iff` | existence, and `NoClone` | existence (not restated) |
| `reincorporates_iff`, `reincorporates_indep` (resurrection) | existence, and `NoClone` in the receiving world | existence (not restated) |

And three statements of Badiou's, now settled for Book I.

| Statement | Verdict |
|---|---|
| "The formal distortion … does not carry over into the consequences" (p. 534) | **True for the treatment of points after the repair of "other than `ε`"; false for it as written.** Uniqueness is needed at exactly one place, the trace, and there it is decisive: one clone makes the present empty. |
| Formula 8 (p. 487): an incorporated element of maximal existence is `ε` | It is exactly `NoClone`. False in general; true iff the trace's atom has a single prescriber. The first step of p. 491 is the same statement. |
| A growing body treats more (p. 52) | Still false. Under existence the body contributes at most the one bit "is the trace cloned?", and that bit can only *remove* points from the present, never add any. |

## 6. What it means

**The body matters by one bit, and the bit is an artifact.** Finding 29 said what a body can do is
fixed by the world. The split shows what it was resting on. Under existence alone the body's contribution
to the present is a single yes or no, whether the trace has a clone, and that answer is not an
invariant of the world: doubling an object gives an isomorphic object of the world with a clone, and
the quotient by "prescribes the same atom" removes clones. So the dependence on the body that
survives is a dependence on how the object is *presented*. The repair that the project has made
everywhere else (compare "organ", Finding 18) works here too: read the efficacious part up to atoms,
and the present is the set of treatable points, with no uniqueness needed.

**A structural reason.** By `Le_iff_loc` every element of the body of `ε` prescribes the atom
`ε ⌠ Ex`, determined by its degree of existence. So, up to atoms, the body is the set of degrees that
some body element realizes. Existence says every degree is realized (`exists_body_elem`); uniqueness
says each is realized once. That is why the present is read off the transcendental: the body is a
copy of `T`. The recurring pattern of the paper (Section 16, "appear identical, are identical") is
visible here too, and it is now located: every place where the proofs need uniqueness (Findings 1, 9
and 11, formula 8, the well-definedness of an organ, Book V's destruction theorem) is a place where
`a ↦ Id(a, ·)` is used as if it were one-to-one.

**Which half makes the body matter?** This answers Section 19.1, item 1. Weaken uniqueness and the
body matters only through its clone; weaken existence and it matters fully, in both directions
(§4, item 7), because then which degrees the body happens to realize decides what it can treat. That
is the weak half in Veilahti's sense, since existence is the gluing. But the price is the same: in the
world nothing changes, because every `T`-set is isomorphic in the topos to a materialist one
(`World.equivIndexed`, paper Section 11.2), so the dependence is again on presentation. To make the
body matter *in the world*, the definition of the body has to be changed, not the postulate weakened.

**Negative results are cheap, positive results are dear.** Everything Book I says about worlds that
admit *no* truth holds as soon as the trace can be restricted to every degree. What it says about
worlds that *do* admit one needs the full gluing, and, on the literal definitions, uniqueness at the
trace. This matches the paper's reading of Book VII ("truths are rare", p. 491): rarity is robust;
existence is the delicate claim.

**What Veilahti's split would change.** If worlds were not localic, "point" would be the first thing
to change (§3). A Grothendieck world has points with symmetries and local points, and Book VI's points
`T → 2` see only the global shadow. The five conditions, the present and the body are all stated in
terms of those points. Whether Book I's results survive a non-localic world is therefore a question
about a new formalization of Books III and VI over a general site (Mathlib has sites and sheaves; the
library's `World T` is the frame case), not about the postulate as stated. Veilahti's diagnosis is not
refuted by the fact that both halves hold in the library. It is the reason the library cannot see
what he sees: Badiou's format builds in the localic reduction.

## 7. Limits and what is not done

- **I did not read Veilahti's text.** I read paraphrases of Sections 1 to 9 through a summarizing
  tool, never saw Sections 10 to 12, and quote none of it. The two reported statements I dispute (§1.2)
  may be the reader's slips. The identification of Badiou's postulate with the strong half rests on
  that reader's report of his follow-up paper and on a blog summary.
- **The translation is mine.** Existence as the weak half and uniqueness as the atomistic half is an
  analogy with a stated limit (§3). Veilahti's split is not formalized as such: `Sets^G` and the point
  groupoid are argued in prose.
- **The atom-level conditions are not all restated.** `treatsR_iff` is proved; the conditions, life and
  resurrection under the repaired reading follow by the same proofs but are not written out.
- **Book V** (destruction, `huniq`) needs uniqueness of the inexistent (`strict_inexistent_unique`,
  `twoInexistents`), and I did not re-test it here beyond naming it.
- **A genuine event with a clone** is only exhibited by the audit (`Audit.BodyEvent`, over the two-valued
  transcendental, where nothing is treated anyway). A genuine event over a chain whose post-evental
  world has a clone of the trace, so that the literal present is empty while the repaired one is the
  treatable set, is easy to build from `thicken` but is not built.
- **The converse of `Materialist.localizes` and `.envelopes`** (that restriction at every element plus
  gluing for every compatible family is the whole postulate) is not proved; the file only records
  what Book I uses.

## Proposed paper findings (for the editor; ROADMAP numbers in brackets)

- **61 [54]. Book I needs uniqueness at one place only, the trace, and formula 8 is that place.**
  `treats_iff_of_materialist`, `noClone_iff`, `not_treats_of_clone`, `present_dichotomy`.
- **62 [55]. Read "other than `ε`" up to atoms and uniqueness is not needed; the notion of treating
  is not invariant under isomorphism of worlds.** `treatsR_iff`, `thickenIso`, `doubled_chain`.
- **63 [56]. Without existence the body matters, in both directions** (the first answer to
  Section 19.1, item 1, with its price: dependence on presentation). `treated_not_treatable`,
  `treatable_not_treated`.
- **64 [57]. The negative results of Book I need only restriction of the trace.**
  `treatable_of_treats_of_localizes`, `not_lives_of_localizes`,
  `classical_nobody_lives_of_localizes`.
- **65 [58]. Veilahti's two halves both hold in Badiou's format; the cut that bites is existence against
  uniqueness, which is p. 251 against pp. 534 to 535.** `World.hom_ext_atoms`,
  `strictMaterialist_iff`; the two reported statements of Veilahti that fail as reported (§1.2).
