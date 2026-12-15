*Folded into paper.md, Section 24.1 (Findings 54–55), with rows in Section 28 and Appendix A (2026-12-15).*

# The constructible universe: Meditations 27 to 29 and Appendix 4 (pp. 281 to 314, 453 to 455)

*Note for the paper (not yet folded in). Lean files: `BeingAndEvent/Constructible.lean` and
`BeingAndEvent/ConstructibleReals.lean`, built on the vendored constructible library
`ZFCForcing/Constructible/` (Gödel's inner model theorem, `V = L` in `L`, `L ⊨ CH`; Chucheng
Xiang's work, see `ZFCForcing/README.md`). Page numbers are those of the Continuum translation
(Feltham, 2005), checked against the page images, not only the text layer. It closes the open
item "Meditations 27 to 29, claim by claim" of Milestone 12. Findings 47 and 48 of the ROADMAP;
the paper's editor decides the paper numbers (the next free one is 54).*

## 1. What Badiou says

**Meditation 27 (pp. 281 to 285)** names three "orientations of thought" before the excess of
the state, and attaches each to a mathematical doctrine: "To the first orientation corresponds
the doctrine of constructible sets, created by Godel and refined by Jensen. To the second
orientation corresponds the doctrine of generic sets, created by Cohen. The correspondence for
the third is the doctrine of large cardinals" (p. 284). The first thinks that the state
should only count the parts that language can name; the second thinks that the unnamable parts
are the essential ones; the third bounds errancy from above by very large multiples.

**Meditation 28 (pp. 286 to 294)** is the philosophical portrait of the first orientation:
nominalism, language as "a law of being", and "there is no place for an event to take place"
(p. 289). It has two small pieces of mathematics, both right. Ordinals are "transitive
intrications" (p. 286): every element is also a part. And the pure ultra-one, the multiple
that "has itself alone as element", cannot be told from its singleton: "It cannot
differentiate itself from the latter, neither extensionally, nor by any property"
(pp. 289 to 290). That is extensionality: if `a = {a}` then `{a} = a`.

**Meditation 29 (pp. 295 to 314)** is the mathematics, in seven sections.

1. *The constructible hierarchy* (pp. 296 to 299). For a set `a`, `D(a)` is the set of parts of
   `a` definable by an "explicit formula" "whose field of application, parameters, and
   quantifiers are solely referred to a itself" (p. 297): "'there exists' is understood as
   'there exists in a'; 'for all' is understood 'for all elements of a'" (p. 297). Then
   `L₀ = ∅`, `L_{S(α)} = D(L_α)`, `L_λ = ⋃_{β<λ} L_β` (p. 298), and a set is constructible if
   it belongs to some level (p. 299).
2. *The hypothesis of constructibility* (pp. 299 to 302). `(∀y)(∃α)[y ∈ L_α]` is "irrefutable
   within the framework of the Ideas of the multiple ... if, of course, these Ideas are
   themselves coherent" (p. 300). The proof: relativize every axiom to `L`, then show that
   the statement holds in `L`.
3. *Absoluteness* (pp. 302 to 303). A formula is absolute if its restriction to `L` is equivalent
   to it. Union is absolute, and so is the function `α ↦ L_α`. So "the hypothesis that every set
   is constructible is thus a theorem of the constructible universe" (p. 303), and it cannot
   be refuted. Then the empirical remark: "no mathematician could ever exhibit a
   non-constructible multiple. The classic sets of active mathematics (whole numbers, real and
   complex numbers, functional spaces, etc.) are all constructible" (p. 303).
4. *Foundation* (pp. 304 to 305): under `V = L` "the axiom of foundation [is reduced] to the rank
   of a theorem" (p. 304), by an argument about the first level at which a set appears.
5. *Choice* (pp. 305 to 306): a definable global well-order, so choice "is no longer anything
   more than a sinecure" (p. 306).
6. *The normalization of excess* (pp. 307 to 309): the generalized continuum hypothesis holds
   in `L`: "if ω_α is a constructible cardinal, the set of its constructible parts has ω_{S(α)}
   as its cardinality" (p. 307). The concept of cardinal "is not absolute" (p. 307).
7. *The limits of the constructible* (pp. 309 to 314): `L` is "narrow", and large cardinals
   (inaccessible, Mahlo, measurable, Ramsey) show how much it excludes: Scott (1961) and
   Rowbottom (1971).

**Appendix 4 (pp. 453 to 455)** proves "every ordinal is constructible".

## 2. What the vendored library already gave

For any model `M` of ZFC (a type with an `L_ZFC`-structure), `ZFCForcing/Constructible/` proves
the following. The names are the library's.

| Badiou | Library |
|---|---|
| definable parts `D(a)`, quantifiers and parameters restricted to `a` (pp. 297 to 298) | `defPowM`, with `mem_defPowM_of_realizeInM` (every part definable over `(X, ∈)` with parameters in `X` lies in `defPowM X`) |
| `L₀ = ∅`, `L_{S(α)} = D(L_α)`, `L_λ = ⋃` (p. 298) | `L_M`, `L_M_zero`, `L_M_succ`, `L_M_limit` |
| levels are transitive (Appendix 4, p. 454) | `L_M_isTransitive`, `L_M_mono` |
| every ordinal is constructible (Appendix 4) | `InL_of_ord`, `ord_sub_L_M`, `ord_mem_L_M_succ` |
| "constructible" `L(y)` (p. 299) | `InL`, `birthL`, `birthL_spec` |
| the axioms hold in `L` (p. 300) | `LModel_models_ZFC` (all of ZFC, including foundation and choice, not only Badiou's seven) |
| `L` closed under pairs, union, constructible parts (p. 300) | `InL_pair`, `InL_sUnion`, `InL_powerset_L` |
| "every set is constructible" holds in `L` (p. 303) | `LModel_models_σ_VeqL` (`σ_VeqL` is the library's first-order form of `V = L`, written with an explicit witness for the recursion, since the language has no function symbols) |
| the global well-order, choice in `L` (pp. 305 to 306) | `LModel_models_axChoice`, `woL_M_isWellOrder` |
| the condensation lemma behind the "fundamental lemma" (p. 309) | `condensation_L` |
| `L ⊨ CH` (pp. 307 to 309, for `α = 0`) | `LModel_models_CH`, `CH_consistent` |
| `|L_{ω₁}| ≤ ω₁`, `|D(X)| ≤ κ` if `|X| ≤ κ` | `cardLeM_L_M_omega1`, `cardLeM_defPowM` |

What it does **not** state: absoluteness of the hierarchy (that `L_α` computed inside `L` is
`L_α`), the generalized continuum hypothesis in `L` (only `2^ℵ₀ = ℵ₁`), any statement of Gödel's
relative consistency starting from ZF (the ambient model is assumed to satisfy choice), and
nothing about large cardinals.

## 3. What Lean checks here

All results below depend only on `propext`, `Classical.choice`, `Quot.sound`. They hold for every
model of ZFC unless said otherwise.

### 3.1 `Constructible.lean`

* **`defPow_empty`, `L_one`.** `D(∅) = {∅}` and `L₁ = {∅}`. Badiou's conclusion (p. 298) is
  right; his sentence "there is only one such part: {∅}" is a slip of wording, see 4.
* **`birthL_succ`: Badiou's exercise (p. 299).** "Note that if y belongs to a level, it
  necessarily belongs to a successor level L_{S(β)} (try to demonstrate this, by showing how a
  limit level is only ever the union of all the inferior levels)." The first level that
  contains a constructible set `x` is `S(β)` for some `β`, and `x ∈ D(L_β)`, that is, `x` is a
  definable part of `L_β`. Not zero, because `L₀` is empty; not a limit, because then `x` would
  already be in an earlier level.
* **Foundation from the levels (pp. 304 to 305).** `birthL_mem_lt`: if `y ∈ x` and `x` is
  constructible, then `y` is constructible and born strictly earlier (`birthL y ∈ birthL x`).
  This is Badiou's argument: `x` first appears at `S(β)` as a definable part of `L_β`, so
  `x ⊆ L_β`, so `y ∈ L_β`. `InL_not_mem_self` is his own corollary, proved as he does: if
  `a ∈ a` then `a ∈ L_β`, against the first appearance. `wellFounded_of_birth` is the abstract
  statement (a map into a well-founded order that strictly increases along `∈` makes `∈`
  well-founded) and `wellFounded_L_of_ordinals` the instance: if `∈` is well-founded on the
  ordinals of `M`, it is well-founded on the constructible sets of `M`.
* **`not_cardLt_between` and `not_cardLt_powerset_succCardM`: p. 308.** There is no cardinality
  strictly between `κ` and its successor cardinal, and `¬ |𝒫(κ)| < κ⁺` (Cantor plus the first
  fact). So the strict inequality that Badiou prints on p. 308 cannot be the step he needs.
* **`VeqL_consistent`.** `Consistent ZFC → Consistent (insert σ_VeqL ZFC)`: if ZFC has a model,
  so does ZFC together with "every set is constructible". This is the formal content of "the
  hypothesis of constructibility is irrefutable" (pp. 299 to 303). The proof is the one Badiou
  sketches (take the constructible universe of the model), through the library's
  `LModel_models_ZFC` and `LModel_models_σ_VeqL`.

### 3.2 `ConstructibleReals.lean`

The remark on p. 303 is about what is constructible in the universe of ontology, not in `L`. To
test it one has to compare `L` with the model it sits in. The vendored library never does: it
works inside `LModel M`. So the first part of the file proves that `LModel N` computes the basic
notions of `N` correctly, for any model `N` of ZFC:

* `val_pairM`, `val_opairM`, `val_sUnionM`: pairs, ordered pairs and unions computed in `L` are
  those of `N`. **`val_sUnionM` is Badiou's own example of absoluteness** (pp. 302 to 303): "if
  one has L(a) then ⋃a = (⋃a)^L".
* `isOrdinalM_val_iff`, `isLimitOrdM_val_iff`: "to be an ordinal" is absolute (p. 307: the
  concept of cardinal "in contrast to that of ordinal, is not absolute"), and so is "to be a limit
  ordinal". `val_omegaM`: the `ω` of `L` is the `ω` of `N`.
* `val_isFuncM`, `val_appM`, `val_isInjM`, `val_isBijM`: a function, injection or bijection of `L`
  is one of `N`. Hence **`isCardinalM_L_of_isCardinalM`: every cardinal of `N` is a cardinal of
  `L`** (L has fewer bijections, so it can only gain cardinals). This is the direction of p. 307
  that is a theorem. The converse, "it is possible, given an ordinal α, that it be a cardinal in
  the constructible universe, and not in the universe of ontology", is as Badiou says possible
  and, in ZFC alone, never provable (it would need a non-constructible bijection; and
  `VeqL_consistent` shows ZFC cannot give one).

Then the theorem about the reals:

* **`CH_of_reals_constructible`: if every real (every subset of `ω`) of a model `N` of ZFC is
  constructible in `N`, then `N ⊨ CH`.** Gödel's argument, relativized. Inside `L`, `CH` gives a
  bijection between `𝒫(ω)^L` and `ω₁^L`. It is still a bijection in `N` (transfer lemmas). If all
  reals of `N` are constructible, `𝒫(ω)^L` is `𝒫(ω)^N`. And `ω₁^L ⊆ ω₁^N`, because each ordinal
  below `ω₁^L` is countable in `L`, hence in `N`. So `|𝒫(ω)^N| ≤ ω₁^N`, and Cantor gives the
  other inequality.
* `CH_of_powerset_omega_constructible`: the same if the *set* of reals `𝒫(ω)` is a constructible
  set (a set of `L` has only constructible members).
* **`cohen_extension_has_nonconstructible_real` and
  `cohen_extension_powerset_not_constructible`**: for a generic filter `G` over Cohen's poset in a
  countable model `M` of ZFC, the extension `S(♀) = M[G]` has a subset of `ω` that is not
  constructible in `M[G]`, and its set of reals `𝒫(ω)` is not a constructible set. Proof: the
  extension satisfies `¬CH` (the library's `cohen_models_not_CH`, Meditation 36), so by the
  previous theorem not every real is constructible.

## 4. Claim by claim

*Verdicts.* **Confirmed (Lean)**: checked here or by the vendored library. **Confirmed
(literature)**: a standard theorem, not formalized. **Slip**: a printed statement that is wrong
but is repaired by what the text means. **Fails**: false as a claim about ZFC.

| Page | Badiou's claim | Verdict |
|---|---|---|
| 283 to 284 | three orientations; constructible sets "created by Godel and refined by Jensen", generic sets by Cohen, large cardinals | Confirmed (history: Gödel 1938 to 1940, Jensen's fine structure 1972, Cohen 1963). Philosophical, nothing to check |
| 286 | ordinals are "transitive intrications" | Confirmed: a transitive set of transitive sets (`IsOrdinalM`) |
| 289 to 290 | `a` with only itself as element is not told from its singleton | Confirmed, extensionality |
| 296 to 298 | `D(a)`, `L₀ = ∅`, `L_{S(α)} = D(L_α)`, unions at limits | Confirmed (Lean): `defPowM`, `L_M_zero`, `L_M_succ`, `L_M_limit` |
| 298 | "there is only one such part: {∅}. Therefore ... L₁ = {∅}" | **Slip**, conclusion right: the only definable part of `∅` is `∅`; `{∅}` is the set `D(∅)` of definable parts (`defPow_empty`, `L_one`). Appendix 4, p. 453, has it right: "The sole part of the void being the void" |
| 299 | a set first appears at a successor level, as a definable part of the level before ("try to demonstrate this") | Confirmed (Lean): `birthL_succ` |
| 299 to 300 | "it is impossible to demonstrate that some sets are [not constructible]", because "if you demonstrate that such a set is not constructible, it is because you were able to construct it" | The claim is **confirmed** (`VeqL_consistent`). The reason given is **not an argument** and fails as a principle, see 5.2. The right reason is the relativization argument that Badiou gives next (p. 300) |
| 300 | `L` satisfies the seven main axioms (extensionality, parts, union, separation, replacement, void, infinity) | Confirmed (Lean), and more: all of ZFC, `LModel_models_ZFC` |
| 300 to 301 | "the set of constructible parts of a constructible set is constructible, the union of a constructible set is constructible" | Confirmed (Lean): `InL_powerset_L`, `InL_sUnion` |
| 301, App. 4 | every ordinal is constructible | Confirmed (Lean): `InL_of_ord`. The proof in Appendix 4 is sound but uses Replacement without saying so: "take the level `L_γ` as the maximum of the levels to which the elements of α belong" needs the image of `α` under "first level containing β" to be a set. The library proves `α ⊆ L_α` by induction instead |
| 302 to 303 | union is absolute; the function `α ↦ L_α` is absolute for `L`; so "every set is constructible" is a theorem of `L` | Confirmed (Lean): `val_sUnionM`, `LModel_models_σ_VeqL` (the absoluteness of the whole hierarchy is a standard theorem, not stated by the library, which proves directly the consequence needed) |
| 300, 303 | the hypothesis of constructibility "is irrefutable", "if ... these Ideas are themselves coherent" | Confirmed (Lean): `VeqL_consistent` |
| **303** | "no mathematician could ever exhibit a non-constructible multiple. The classic sets of active mathematics (whole numbers, real and complex numbers, functional spaces, etc.) are all constructible" | **Fails** as a statement about ZFC, for the reals and the function spaces. It implies `CH` (`CH_of_reals_constructible`) and is false in Meditation 36's extension (`cohen_extension_has_nonconstructible_real`). True for the whole numbers (`InL_of_ord`), and "could ever exhibit" is right in this sense: ZFC proves no definable set non-constructible (`VeqL_consistent`). See 5.1 |
| 304 | "the mathematician, who only ever encounters constructible sets" | Depends on the previous line |
| 304 to 305 | under `V = L` foundation is a theorem, no ultra-one | Confirmed (Lean): `birthL_mem_lt`, `InL_not_mem_self`, `wellFounded_L_of_ordinals`, see 5.3 |
| 305 to 306 | choice is a theorem: a definable global well-order | Confirmed (Lean): `LModel_models_axChoice`, `woL_M_isWellOrder` |
| 306 | "the axiom of choice is (in general ontology) coherent with the other Ideas of the multiple" | Confirmed (literature): Gödel, `Con(ZF) → Con(ZFC)`. The library proves `Con(ZFC) → Con(ZFC + V = L)` and takes choice in the ambient model |
| 307 | the concept of cardinal is not absolute; `L` may have "more numerous" cardinals; "it is possible" will never be "it is sure" | Confirmed. Lean: ordinals absolute (`isOrdinalM_val_iff`), every cardinal of `N` is a cardinal of `L` (`isCardinalM_L_of_isCardinalM`). The converse needs a non-constructible bijection, which ZFC cannot supply |
| 307 to 309 | GCH holds in `L`: `|pᴸ(ω_α)| = ω_{S(α)}`, from `|L_α| = |α|` and a "fundamental lemma" (every constructible part of `ω_α` is in some `L_γ`, `γ < ω_{S(α)}`) | Confirmed (literature: Gödel 1938 to 1940; Jech, *Set Theory*, chapter 13). In Lean only for `α = 0`: `LModel_models_CH` |
| 308 | "(since `\|L_{S(ω_α)}\| = ω_{S(α)}`)" | **Slip**: `L_{ω_{S(α)}}` is meant. For infinite β, `\|L_β\| = \|β\|` (Badiou's own lemma on the same page), so `\|L_{S(ω_α)}\| = ω_α`, not `ω_{S(α)}`. The previous sentence has the right index: "`\|L_{ω_{S(α)}}\| = ω_{S(α)}`" |
| 308 | "`\|pᴸ(ω_α)\| < ω_{S(α)}`", then with Cantor and "between ω_α and ω_{S(α)} there is no cardinal" it is "evident" that `\|p(ω_α)\| = ω_{S(α)}` | **Slip**: `≤` is needed. With `<` as printed the two facts contradict each other (`not_cardLt_powerset_succCardM`); with `≤`, Cantor and "no cardinal between" give equality. The text says "at the most equal" just before, so `≤` is the intent |
| 310 | `L` "is narrow ... it contains the least possible multiples"; "language ... never surpasses the denumerable" | Confirmed in the sense that `L` is the smallest inner model and `\|D(X)\| ≤ \|X\|` for infinite `X` (`cardLeM_defPowM`); each definable part is named by a finite formula |
| 311 | weakly inaccessible, strongly inaccessible, "a matter of decision"; `α < π ⇒ \|p(α)\| < π` | Confirmed (literature; their existence is unprovable by Gödel's second incompleteness theorem) |
| 311 | "the Mahlo cardinals are still larger than the first inaccessible cardinal π, which itself has the property of being the πth inaccessible cardinal (thus, ... the set of inaccessible cardinals smaller than it has π as its cardinality)" | **Slip** (garbled, perhaps in translation): the first inaccessible has no inaccessible below it. The property "`π` is the `π`-th inaccessible, with `π` inaccessibles below it" belongs to a Mahlo cardinal `π` (the inaccessibles below a Mahlo cardinal are stationary, so unbounded) |
| 312 | a measurable cardinal is Mahlo; Scott (1961): `V = L` has no measurable cardinal | Confirmed (literature) |
| 312 to 313 | Ramsey cardinals: definition, inaccessible, weakly compact | Confirmed (literature). The definition is `π → (π)^{<ω}₂` |
| 313 | Rowbottom (1971): if a Ramsey cardinal `π` exists and `ω_α < π` then `\|pᴸ(ω_α)\| = ω_α` (so `pᴸ(ω₀)`, "the constructible continuum", is countable); the `ω₁` of `L` "is not ... a cardinal" in general ontology, and constructivism "creates 'false cardinals'" | Confirmed (literature). This is the other face of `CH_of_reals_constructible`: with enough large cardinals `L` has too few reals; in a Cohen extension it has too few as well, though no large cardinal is used |
| 314 | quotations from Lévy | Not checked |

## 5. What it means

### 5.1 The empirical remark is the normalization of excess, assumed in advance

Badiou presents p. 303 as a fact of mathematical practice and as a reason for the "naturalness"
of constructibility: "The mathematician, who only ever encounters constructible sets" (p. 304),
for whom the hypothesis is "however homogeneous it may be to the reality that they manipulate".
But for the real numbers and the function spaces it is not an empirical matter, it is a set-theoretic
one, and independent of ZFC. A set is constructible iff it belongs to some `L_α`. The set `ℝ`
(here, `𝒫(ω)`) is constructible iff every real is, because a set of `L` has only constructible
members (Lean: `CH_of_powerset_omega_constructible`), and conversely, when all reals are
constructible, `ℝ` is `ℝ^L`, a set of `L` (standard, not formalized here). And that statement is
stronger than the continuum hypothesis: `CH_of_reals_constructible`.

So the remark of p. 303, read as a claim about the real line, already contains the main result
of section 6: that the state of `ω₀` has the smallest possible size. In section 6 (pp. 307 to 309)
this is presented as a consequence of the hypothesis, "the state succeeds the situation" (p. 309);
on p. 303 it appears beforehand, as an observation about the reals in actual mathematics. The two
cannot both be right: if constructibility of the reals were an empirical given, CH would be
too. What is true is the weaker and honest thing that Badiou says on p. 310: "Without the
possibility of exhibiting at least one non-constructible set one cannot know to what degree
constructivist thought deprives us of multiples", that is, the loss is "rationally
incalculable". For the continuum the loss is exactly calculable *given the model*: in the Cohen
extension that Meditation 36 builds, `L` is missing a real, and in fact `|𝒫(ω)|` is at least `ω₂`
there while `L` thinks it is `ω₁`. The remark of p. 303 does not survive the passage from the
constructible situation to the generic one, which is what Meditations 33 to 36 are about.

### 5.2 Two senses of "to define", and the failure of the nominalist argument

Meditation 28 says of the indeterminate part: "The nominalist is always justified in saying that
this counter-example, because it has been isolated and described, is in fact an example"
(p. 289), and Meditation 29: "if you demonstrate that such a set is not constructible, it is
because you were able to construct it. How indeed can one explicitly define such a multiple
without at the same time showing it to be constructible?" (pp. 299 to 300). This looks like
a principle: whatever the language can pick out is constructible.

It is false, and the Lean results show where. The definition that counts for the hierarchy is
*immanent*: the formula's quantifiers range over the level `L_β` alone ("'there exists' is
understood as 'there exists in a'", p. 297; they "do not import anything which is external to a",
p. 298). A part defined that way is constructible by the definition of `L_{S(β)}`. But set
theory also lets one define a set by a formula whose quantifiers range over everything.
`𝒫(ω)` is such a set: "the set of all subsets of `ω`", no parameters. In the Cohen
extension it is defined, in the language of set theory, and it is not constructible
(`cohen_extension_powerset_not_constructible`). So a set can be explicitly defined without being
constructible. What is true is the weaker statement of p. 300, which Badiou gives right after the
nominalist slogan: ZFC cannot *prove* of any defined set that it is not constructible, because
`V = L` is consistent (`VeqL_consistent`), and then every defined set is. The reason is
relativization, not that definition is construction. And Badiou says what escapes it: "this
aporia of the indeterminate, of the indiscernible, can be circumvented ... such is the entire
point of the thought of the generic" (p. 300). The Lean theorem is exactly such a circumvention
for the reals: in the generic situation there *is* a non-constructible real, not exhibited but
guaranteed by `¬CH`.

### 5.3 Foundation as a theorem: what is shown

On pp. 304 to 305 the hypothesis of constructibility makes foundation, and with it the
non-existence of ultra-ones, a theorem: "We have no need here of the axiom of foundation". The
Lean proof of the key step (`birthL_mem_lt`) is a transcription of his argument and shows it is
correct, and that it uses only the definition of the levels: the first level that contains `x` is
`S(β)`, `x ⊆ L_β`, so every member is born at `β` or before. One reservation about what Lean
certifies. The vendored library works over models of ZFC, where foundation is already an axiom,
so Lean cannot certify that foundation was not used along the way; the abstract statement
`wellFounded_of_birth` is the form without it. The philosophical weight is as Badiou says: in
the constructible universe the exclusion of the event is "necessary (and not decided)", a
property of the hierarchy and not of a special axiom (p. 305). What it is *not* is evidence
that ontology outside `L` agrees. Meditations 35 and 36 reintroduce no ultra-one, because the
generic extension satisfies foundation too; there the exclusion of the event is still by the
axiom of foundation (Meditation 14), and constructibility changes only the status of the
exclusion, from decided to deduced.

### 5.4 Cardinals, and how the constructible can mismeasure

Two facts say what the constructible measure of the continuum is worth. (a) `L` never loses a
measure: every cardinal of the universe is a cardinal of `L` (`isCardinalM_L_of_isCardinalM`), and
`ω₁^L ≤ ω₁`. (b) What `L` can do is over-count or under-count. An ordinal can be a cardinal in `L`
and countable outside: Rowbottom's theorem (p. 313) makes `ω₁^L` countable when a Ramsey cardinal
exists, so that constructivism "creates 'false cardinals'". And with no large cardinal at all,
Meditation 36's extension has at least `ω₂` reals where `L` counts `ω₁`: the constructible reals
are a small part of the real line. `CH_of_reals_constructible` is the bridge between the two: the
constructible count of the continuum is the real one as soon as no real is missing from `L`. This
is the precise form of Badiou's "possible, never sure" (p. 307), and of the trade he names on
p. 313: constructivism buys a minimal and measurable excess at the price of reducing the set of
parts to the nameable ones, "excess, then, is not measured but cancelled out".

## 6. Proposed findings for `paper.md` (the editor decides the numbers)

* **"The classic sets of active mathematics are all constructible" (p. 303) is not a theorem,
  and the nominalist reason given for the irrefutability of constructibility (pp. 289, 299 to
  300) fails as a principle.** The remark is stronger than the continuum hypothesis (Lean:
  `CH_of_reals_constructible`, `CH_of_powerset_omega_constructible`) and false in the Cohen
  extension of Meditation 36 (`cohen_extension_has_nonconstructible_real`,
  `cohen_extension_powerset_not_constructible`): the set of reals there is explicitly defined
  and is not constructible. The claim that constructibility is irrefutable is right
  (`VeqL_consistent`); it follows from relativization, not from the idea that a definition is a
  construction. Badiou's own p. 310 ("rationally incalculable") is the correct statement.
* **Meditation 29 is otherwise sound, with four slips of exposition** (pp. 298, 308, 308, 311).
  Lean confirms the successor-level exercise (`birthL_succ`), the first levels, foundation from
  the levels, the irrefutability of `V = L`, the absoluteness of union and of "ordinal", the
  direction of cardinal absoluteness, and `L ⊨ CH`. The slips: "the only part is `{∅}`" for
  `∅` (p. 298); "`|L_{S(ω_α)}| = ω_{S(α)}`" for `L_{ω_{S(α)}}` (p. 308); "`|pᴸ(ω_α)| <
  ω_{S(α)}`" for `≤`, which as printed contradicts Cantor's theorem (p. 308,
  `not_cardLt_powerset_succCardM`); the first inaccessible "is the π-th inaccessible" (p. 311),
  which is a property of Mahlo cardinals. Appendix 4's use of the "maximum of the levels" needs
  Replacement without saying so. Everything on large cardinals (Scott, Rowbottom, Ramsey) is
  correct and rests on the literature.

## 7. What is not done

* **GCH in `L` for every `ω_α`** (pp. 307 to 309). The library has `α = 0` only; its proof is
  specific to a countable Skolem hull. The general case is Gödel's theorem and needs the
  absoluteness of the hierarchy inside `L`.
* **Absoluteness of the level function** (pp. 302 to 303): `L_α` computed in `L` is `L_α`. The
  library avoids it; `LModel_models_σ_VeqL` is what Badiou's argument needs.
* **Gödel's relative consistency of choice from ZF** (p. 306). The library assumes choice in the
  ambient model, so `Con(ZF) → Con(ZFC)` is not stated.
* **An explicit non-constructible real in `S(♀)`** (the Cohen real).
  `cohen_extension_has_nonconstructible_real` gives existence from `¬CH`. Showing that the
  generic real itself is not constructible needs that forcing does not change `L`.
* **Scott, Rowbottom, the large cardinal claims** (pp. 311 to 313): literature.
