*Folded into paper.md, Part IV, Sections 20–25 and 28 (Findings A–D are 35–38 there, the point-of-excess observation is 39) (2026-12-15).*

# Note for the editor: the mathematics of *Being and Event*

Lean files: `BeingAndEvent/` (a second library in the same Lake project,
built by default). Page numbers refer to the Continuum translation by Oliver
Feltham (2005). All of it builds without `sorry`.

This note answers a question Jacob asked: *could we prove that mathematics =
ontology, and what is Badiou's argument for it?* The short answer is that the
thesis cannot be a theorem, and Badiou says so himself. What can be tested is
whether the mathematics he uses to support it says what he says it says. We
tested every mathematical claim of the ontological meditations that Mathlib
can reach, from the void (Meditation 4) to the names of the generic extension
(Meditation 34). Most hold exactly as stated. Four do not hold as written;
one of them (Easton's theorem) is a substantive misstatement that understates
his own thesis.

---

## 0. The thesis and why it is not a theorem

Badiou's founding claim is that "mathematics is ontology-the science of
being qua being" (p. 4). The argument, assembled from the Introduction and
Meditations 1–5, runs:

1. **The one is not.** Unity is never given; it is the result of an
   operation, the "count-as-one". The meditations open from "the following:
   the one is not" (p. 23).
2. Hence being, prior to any count, is pure multiplicity: multiples of
   multiples, with no atoms of unity at the bottom. What is at the bottom is
   nothing, the void.
3. A discourse on being qua being must therefore speak of multiples without
   ever defining "the multiple" as a kind of one. Axiomatic set theory does
   exactly this: it never says what a set is, has one primitive relation
   (∈), and asserts outright the existence of exactly one thing, the empty
   set.
4. So set theory, and mathematics as built on it, *is* the discourse of
   being qua being. The empty set's name is "the proper name of being"
   (p. 59).

Step 4 identifies a formal theory with "being". That identification is not a
statement inside the theory, so no proof assistant can prove it. Badiou is
explicit:

> "The thesis 'ontology = mathematics' is meta-ontological: this excludes it
> being mathematical, or ontological." (p. 13)

What the thesis *does* commit him to is that each ontological claim in the
book is backed by a theorem of ZFC. That is checkable, and it is what the
files below check. Mathlib's `ZFSet` is a model of ZFC (with foundation and
choice) built inside Lean; we use it as "the ontological situation".

---

## 1. The void and the inconsistency of the whole (Meditations 3–5) — `Void.lean`

**Badiou.** The axiom of the void "will begin with an existential
quantifier" (p. 68); it is the "existence of an inexistent". On its
uniqueness he takes a stand against the mathematicians, who say the empty
set is unique "after the axiom of extensionality": "the unicity of the
void-set is immediate because nothing differentiates it, not because its
difference can be attested" (p. 68).

On separation (Meditation 3): language "cannot, alone, institute the
existence of the pure multiple" (p. 48); a property separates a part only
from a multiple already given.

**Lean.**

- `void_unique`: any two multiples with no elements are equal.
- `void_subset`, `eq_void_of_subset_all`: the void is included in every
  multiple, and it is the only multiple with that property ("the void is
  presented everywhere in its lack ... as inclusion", p. 86).
- `russellPart α` = `{β ∈ α | β ∉ β}`; `russellPart_notMem`: it is never an
  element of `α`. `no_universal_multiple`: there is no set of all sets.
  `no_russell_multiple`: no set is exactly `{x | x ∉ x}`.

**Comment.** The Lean proof of uniqueness is the extensionality proof, and it
is the only proof there is. But it bears Badiou out in a precise sense: when
both sets are empty, extensionality is applied vacuously. No element is ever
inspected, so no difference is "attested". The two readings coincide
formally.

---

## 2. Belonging, inclusion, and the point of excess (Meditations 7–8) — `Excess.lean`

**Badiou.** Presentation is belonging (`∈`), representation is inclusion
(`⊆`), and the *state* of a situation counts its parts, the power set.
Typology (p. 99):

> "I will call normal a term which is both presented and represented. I will
> call excrescence a term which is represented but not presented. Finally, I
> will term singular a term which is presented but not represented."

The theorem of the point of excess (p. 84–85): "there is always-whatever a
is-at least one element (here y) of p(a) which is not an element of a ...
Inclusion is in irremediable excess of belonging." His proof separates the
"ordinary" elements of `a` (those with `β ∉ β`) and runs Russell's argument.
He calls the self-belonging multiples "evental", anticipating Meditation 17.

**Lean.**

- `Normal`, `Singular`, `Excrescent`; `normal_or_singular`.
- `point_of_excess`: every `α` has an excrescence, namely `russellPart α`.
  This is Badiou's proof, and like his it uses only separation.
- `self_excrescent`: under foundation, `α` itself is an excrescence of `α`.
- `russellPart_eq_self`: under foundation the "ordinary subset" of `α` *is*
  `α`, since no multiple belongs to itself.
- `state_not_subset`: the state is never included in the situation.
- `card_lt_card_state`: `|α| < |𝒫 α|` for every `ZFSet` (Cantor).

**Finding (philosophical, not an error).** In ZF with foundation, Badiou's
point of excess is simply the whole situation: the multiple of "ordinary"
elements is `α`, because there are no "evental" (self-belonging) multiples
at all. His proof is more general than it needs to be, and that generality
matters for his argument. Because it uses separation only, the excess of the
state over the situation holds *even in set theories without foundation*,
where self-belonging events can exist. The excess of the state does not
depend on ontology's prohibition of the event (Meditation 18). The two pillars
of his later argument, state and event, are logically independent.

---

## 3. Nature: normal and natural multiples (Meditations 11–12) — `Nature.lean`

**Badiou.** A situation is normal when all its terms are normal; a multiple
is natural when it is normal and all its terms are normal too. Natural
multiples are the von Neumann ordinals. "An ordinal is thus a multiple of
multiples which are themselves ordinals" (p. 133); ordinals are totally
ordered by belonging, "Nature does not know any independence" (p. 136); and
"Nature has no sayable being. There are only some natural beings" (p. 140),
proved by the Burali-Forti argument.

**Lean.**

- `normalSituation_iff_isTransitive`: normal situations are transitive sets.
- `natural_iff_isOrdinal`: Badiou's natural multiples are exactly Mathlib's
  `ZFSet.IsOrdinal`.
- `Natural.mem` (homogeneity), `natural_trichotomy` (universal
  connectedness), `natural_minimal` (every non-empty set of ordinals has a
  least element).
- `nature_does_not_exist`: no set contains every natural multiple. This is
  Badiou's proof on p. 140, line by line.
- `Natural.void_mem`: every non-empty ordinal presents the void.

All verified as stated.

---

## 4. Infinity as a second existential seal (Meditations 13–15) — `Infinity.lean`

**Badiou.** The void is "the only existential Idea which we have retained up
to this point; those multiples which are admitted into existence on the basis
of the name of the void ... are done so in conformity with the constructive
Ideas" (p. 152). Infinity needs "an absolutely new axiomatic decision ...
there exists a limit ordinal. This 'there exists', the first pronounced by us
since the assertion of the existence of the name of the void, is the second
existential seal" (p. 156).

**Lean.** The claim to test is that the void plus the constructive axioms
cannot produce infinity.

- `exists_limit`: the axiom of infinity in Badiou's form ("there exists a
  limit ordinal") holds in `ZFSet`.
- `HF`: hereditarily finite multiples. `hf_void`, `hf_insert`, `hf_pair`,
  `hf_sUnion`, `hf_union`, `hf_powerset`, `hf_sep`, `hf_of_subset`,
  `hf_replacement`: the hereditarily finite multiples contain the void and
  are closed under every constructive Idea (pairing, union, power set,
  separation, replacement).
- `Limit.infinite`, `not_hf_of_limit`: no limit ordinal is hereditarily
  finite.

So the universe built from the void by the constructive axioms alone has no
limit ordinal. Infinity is a genuinely new decision, exactly as Badiou says.
(Precisely: the hereditarily finite sets form a model of every axiom except
infinity, so infinity is independent of the others. We prove the closure
properties that make this so; the metatheorem itself is not stated as a
formal independence result.)

Badiou adds that "although there are two existential axioms, there are not
two Principles" (p. 157): the limit ordinal is woven from the void too. That
is visible in the proof. `Limit.numeral_mem` shows a limit ordinal contains
`∅, {∅}, {∅,{∅}}, …`, built from the void by succession.

---

## 5. Evental sites, history, and foundation (Meditations 16–18) — `Site.lean`

**Badiou.** "I will term evental site an entirely abnormal multiple; that is,
a multiple such that none of its elements are presented in the situation"
(p. 175). "I will term situations in which at least one evental site occurs
historical" (p. 177). And: "in a natural situation there is no such site"
(p. 177). A site is relative: "A multiple is a site solely in situ"
(p. 176).

In Meditation 18 the ontological schema of a site in `α` is an element `β`
with `α ∩ β = ∅`, and foundation "poses that in fact every pure multiple is
historical, or contains at least one site" (p. 185). Then the tension: if
every multiple is historical, what becomes of natural multiples? Badiou's
resolution (p. 188): "the void alone founds an ordinal; more generally, it
alone founds a transitive set (this is an easy exercise tied to the
definition of transitivity)", and "we will say that a set formalizes a
historical situation if at least one Other multiple belongs to it which is
not the name of the void" (p. 189).

The matheme of the event (p. 179): `e_X = {x ∈ X, e_X}`, an event presents
the elements of its site and itself. Ontology forbids it, because
self-belonging contradicts foundation.

**Lean.**

- `IsSite X α` (with `X ≠ ∅`, per p. 189), `Historical`, `Founding`.
- `exists_founding`: foundation as Badiou reads it.
- `not_historical_of_normal`, `not_historical_of_natural`: normal, hence
  natural, situations present no site.
- `historical_or_void_mem`: every non-empty multiple is historical or
  presents the void. This is exactly what foundation yields once void sites
  are excluded.
- `isSite_singleton`, `not_isSite_succ`: any non-empty `X` is a site in `{X}`
  but not in `X ∪ {X}` (relativity of sites). `historical_example`: `{{∅}}`
  is historical.
- `foundedByVoidAlone_of_isTransitive`: Badiou's "easy exercise", proved.
  `Natural.hereditarily_foundedByVoidAlone`: ordinals are void-founded all
  the way down.
- `IsEventAt e X`, `isEventAt_iff` (`e = X ∪ {e}`), `no_event`: no multiple
  is an event at any site.

**Finding A (definition, confirmed with a qualification).** The definition
on p. 175 does not exclude the void: read literally, `∅` is vacuously a site
of every situation that presents it, so every non-zero ordinal would be
historical, contradicting "in a natural situation there is no such site"
(p. 177). Badiou notices this three meditations later and repairs it on
p. 189 by requiring a non-void site. With that repair, everything he says is
correct and is proved above.

**Finding B (a false characterization).** On p. 189 Badiou characterizes
ordinals: "a pure multiple is natural (is an ordinal) if it is founded by the
void alone, and if everything which belongs to it is equally founded by the
void alone". The converse direction holds (`Natural.hereditarily_foundedByVoidAlone`),
but the characterization does not. The counterexample is

  `{∅, 2} = {∅, {∅, {∅}}}`  (`voidFoundedNonNatural_spec`).

Its only founding element is `∅`; the same holds for each of its elements
(`∅` and the ordinal `2`), and for everything below them. But it is not an
ordinal: it presents `2` without presenting `1 ∈ 2`, so it is not transitive,
not even normal. Void-foundation is about the *bottom* of a multiple, while
naturalness (normality) is about every level. In Badiou's terms, a multiple
can be "founded by the void alone" at every depth and still contain singular
terms. The equation "nature = void-founded" is false; "nature = normal at
every level" (his Meditation 12 definition) is the right one.

---

## 6. The errancy of the state's excess (Meditation 26) — `Excess.lean`

**Badiou.** "We know that |p(a)| is larger than a ... This absolute
quantitative excess of the state over the situation is the content of
Cantor's theorem." He also cites König (via Appendix 3): "the cofinality of
the set of parts is quantitatively superior to the set itself". Then Easton
(p. 279–280):

> "given a cardinal λ, which is either ω₀ or a successor cardinal, it is
> coherent with the Ideas of the multiple to choose, as the value of |p(λ)|
> ... any cardinal π, provided that it is superior to λ and that it is a
> successor cardinal."

For `p(ω₀)` it is acceptable "to posit that it is ω₃₄₇, or ω_(ω₀)+18, or
whatever other cardinal as immense as you like, provided that it is a
successor". Hence "the quasi-total errancy of the excess of the state over
the situation".

**Lean.** The three ZFC constraints:

- `easton_cantor`: `κ < 2^κ`.
- `easton_monotone`: `κ ≤ μ → 2^κ ≤ 2^μ`.
- `easton_koenig`: `κ < cf(2^κ)` for infinite `κ` (König).
- `two_power_ne_of_cof_le`, `continuum_ne_aleph_omega`: in particular
  `2^ℵ₀ ≠ ℵ_ω`. The errancy is not total.

**Finding C (Badiou understates Easton).** Easton's theorem says that, for
regular `κ` (which includes `ω₀` and the successors), the only constraints on
`2^κ` are monotonicity and König's `cf(2^κ) > κ`. A successor cardinal
always meets König's constraint (`koenig_of_succ`), so Badiou's "successor"
clause is *sufficient* but not *necessary*. Limit cardinals of large enough
cofinality are also allowed. The cleanest example is `ℵ_(ω₁)`:

- `aleph_omega_one_not_succ`: it is not a successor cardinal;
- `aleph_omega_one_meets_koenig`: it exceeds `ℵ₀` and its cofinality is
  `ℵ₁ > ℵ₀`.

By Easton, `2^ℵ₀ = ℵ_(ω₁)` is consistent with ZFC, but Badiou's paraphrase
excludes it. So the "un-measure" of the state is *larger* than he claims.
The correct statement of what remains decided is also sharper than his: it
is not "be a successor" but "have cofinality above `λ`". This matters
philosophically, because the only surviving law of the excess is a law about
*cofinality*, the way a cardinal is approached from below. That is a
structural constraint, not a size constraint. (Consistency results
themselves need forcing over models of ZFC and are not formalized; what is
formalized is that `ℵ_(ω₁)` passes every constraint ZFC proves.)

---

## 7. Conditions, dominations, and the indiscernible (Meditations 33–34) — `Generic.lean`, `Series.lean`

**Badiou.** A set of conditions `©` carries an order: "If π₁ ⊂ π₂, we will
say that the condition π₂ dominates the condition π₁" (p. 364). Principle
(d): "Every condition is dominated by two conditions which are incompatible
between themselves" (p. 365). A correct part obeys Rd1 (closed under
dominated conditions) and Rd2 (any two of its conditions are dominated by a
third in it). "Let's term domination a set of conditions such that any
condition outside the domination is dominated by at least one condition
inside the domination" (p. 368). "A correct set ♀ will be generic for S if
for any domination D which belongs to S, we have D ∩ ♀ ≠ ∅" (p. 370).

Then Meditation 34: inside S "no generic part exists" (p. 372), because its
exterior is a domination; but for the ontologist outside S, if S is
denumerable, a generic part exists (p. 373–374), constructed by a recurrence
along the list of dominations. "It is a law of being that in every
denumerable situation the state counts as one a part indiscernible within
that situation" (p. 375).

**Lean (`Generic.lean`, for any preorder of conditions).**

- `Compatible`, `ChoicePrinciple`, `IsCorrect` (Rd1, Rd2), `IsDomination`,
  `IsGeneric 𝓜 G` (the parts of `©` that belong to the situation are a
  family `𝓜`).
- `isDomination_iff_isCofinal`: Badiou's dominations are the dense (cofinal)
  sets of forcing.
- `IsCorrect.compl_isDomination`: under principle (d), the exterior of a
  correct part is a domination (pp. 367–368, 372).
- `IsGeneric.notMem`: if the situation contains the exterior of each of its
  parts, no generic part belongs to it. `IsGeneric.not_discernible`: the
  same in Badiou's vocabulary of properties closed under negation.
- `no_absolute_generic`: with every part of `©` available, there is no
  generic part at all ("it seems that God alone can be indiscernible",
  p. 372).
- `exists_generic`: for a denumerable situation, a generic part through any
  given condition exists. Badiou's recurrence is Mathlib's
  `Order.sequenceOfCofinals` (the Rasiowa–Sikorski lemma).
- `exists_indiscernible`: both halves together.

**Lean (`Series.lean`, Badiou's running example of finite 0/1 series).**

- `choicePrinciple`: `<0,1>` is dominated by the incompatible `<0,1,0>` and
  `<0,1,1>`, and likewise for every series.
- `endsInOne_isDomination`, `atLeastOnes_isDomination`,
  `atLeastZeros_isDomination`: "end in a 1", "have at least n 1's" (or 0's)
  are dominations (p. 371).
- `beginsWithOne_not_isDomination`: "but not, note, with 'begin by a 1',
  which does not discern a domination-see for yourself" (p. 371). Seen.
- `onlyOnes_isCorrect`, `onlyOnes_compl_isDomination`: Badiou's discernible
  correct part "only 1's" and its exterior (pp. 367–368).
- `realOf`, `realOf_eq`, `realOf_ne`, `exists_new_real`: a generic part
  determines an infinite 0/1 sequence that differs from every sequence the
  situation can discern. This is Cohen's new real, the concrete shape of
  Badiou's indiscernible.

**Finding D (small).** "A consequence of the rule is that ∅, the empty set,
belongs to every correct set" (p. 366). As defined by Rd1 and Rd2, the empty
part is correct (`isCorrect_empty`) and does not contain `∅`
(`not_bot_mem_empty`). The claim holds for non-empty correct parts
(`IsCorrect.bot_mem`), and generic parts are non-empty
(`IsGeneric.nonempty`), so nothing downstream breaks. Badiou needs
non-emptiness as a third rule, as in the standard definition of a filter.

**Minor slip.** In the existence proof, Rd2 is shown by forming `π₁ ∪ π₂` and
claiming it is a condition in `♀` (p. 374). For series this union is the
longer series, but for general conditions a union of conditions need not be a
condition. The argument goes through by taking `π_n'` itself as the common
dominating condition (as Mathlib's proof does).

---

## 8. Names and the generic extension (Meditation 34, §3–5) — `Names.lean`

**Badiou.** "A name is a multiple whose elements are pairs of names and
conditions" (p. 376). Its referent: "The ♀-referent of a name of the rank α
is the set of ♀-referents of the names which participate in its nominal
composition, if they are paired with a condition which belongs to the
generic part" (p. 380). Canonical names `μ(a) = {<μ(β), ∅> / β ∈ a}` refer to
`a` "whatever the supposed generic part", so `S ⊂ S(♀)` (p. 382). The name
`μ♀ = {<μ(π), π> / π ∈ ©}` refers to `♀` itself: "a name for the
indiscernible, a name, however, which does not discern it" (p. 383).

**Lean.**

- `Name P`: an inductive type of names. Badiou's stratification by nominal
  rank is the type's built-in well-foundedness.
- `ref G μ`: the referent, a `ZFSet`. `mem_ref` is Badiou's definition.
- `rankZero`, `mem_ref_rankZero`: the name `{<∅, π>}` refers to `{∅}` if
  `π ∈ ♀` and to `∅` otherwise (p. 379).
- `check`, `ref_check`: canonical names refer to their multiple whatever
  `♀`, provided the minimal condition is in `♀`.
- `genericName`, `mem_ref_genericName`: the canonical name of the generic
  part refers to (the image of) `♀`.
- `ref_genericName_injective`: one fixed name refers to different multiples
  for different generic parts. That is the precise sense of "a name which
  does not discern it".

**Not formalized.** The restriction to names belonging to a denumerable
transitive model `S`. Without such a model inside Lean, the extension is the
whole universe, and the two results become statements about the calculus of
names. That calculus is exactly what Badiou's argument uses. Also not
formalized are the forcing relation and the truth lemma (Meditations 35–36),
and Cohen's proof that `2^ℵ₀` can be made larger than `ℵ₁`.

---

## 9. Summary of findings

| # | Claim | Page | Status |
|---|---|---|---|
| A | Sites exclude the void; nature has no sites | 175, 177, 189 | True once the p. 189 repair is applied; p. 175 alone makes `∅` a site |
| B | Natural = founded by the void alone, hereditarily | 189 | **False**: `{∅, 2}` |
| C | Easton: any *successor* above λ is a possible \|p(λ)\| | 279–280 | **Understated**: König's cofinality condition is the real constraint; `ℵ_(ω₁)` is allowed |
| D | ∅ belongs to every correct set | 366 | **False** for the empty correct part; true for generic parts |
| — | Point of excess, Cantor, König, nature does not exist, no event, infinity as second decision, indiscernible exists and is not in S, names | various | Verified as stated |
| — | Point of excess does not use foundation | 84–85 | Observation: the excess of the state is independent of the prohibition of the event |
