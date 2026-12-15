*Folded into paper.md, Section 27.7 (Finding 53) (2026-12-15).*

# Cohen's theorem for every cardinal, and the cardinals of the extension (Meditation 36, pp. 419–428)

*Note for the paper (not yet folded in). Lean files: `ZFCForcing/Cohen/CohenForcing.lean`
(the vendored library, now parametrized by the cardinal `δ`) and
`BeingAndEvent/Subject.lean` (end of the section on Cohen's conditions). It closes the
open item "Cohen's theorem for an arbitrary cardinal" left in
`paper/notes/forcing.md`, and uses `paper/notes/forcing-ordinals.md` (the
extension adds no ordinal). Page numbers are those of the Continuum translation
(Feltham, 2005), checked against the page images, not only the text layer.*

## 1. What Badiou says

The aim of Meditation 36 is the "errancy of excess": to show that the quantity of
the state, the cardinal of the set of parts of `ω₀`, has no fixed value. In the
constructible universe it is `ω₁`; the point is that a generic extension can push
it higher. Badiou states the goal with a precise order of choices: "We shall show
that |p(ω₀)| can, in a generic extension S(♀), surpass an absolutely indeterminate
cardinal δ given in advance" (p. 420), where `δ` is "an indeterminate cardinal of
S, such that it is superior to ω₀ (in S)" (p. 420). First a cardinal `δ` of the
situation, then an extension.

The construction (pp. 420 to 422). A condition is a finite set of triplets
`⟨γ,n,x⟩` with `γ ∈ δ`, `n ∈ ω₀`, `x ∈ {0,1}`, never containing both `⟨γ,n,0⟩` and
`⟨γ,n,1⟩` (p. 420): in modern terms, a finite partial function from `δ × ω₀` to
`{0,1}`. A generic part `♀` defines, for each `γ ∈ δ`, the part
`γ(♀) = {n / {⟨γ,n,1⟩} ∈ ♀}` of `ω₀` (p. 422). Appendix 9 shows that these parts
are non-empty and pairwise different. So "within S(♀), |p(ω₀)| is certainly at
least equal to δ, which is an arbitrary cardinal in S superior to ω₀", and the
state exceeds `ω₀` "by as much as one likes" (p. 422).

The worry (p. 423): "Is it certain that δ is still a cardinal in the generic
extension?" If `δ` had collapsed to `ω₀`, the result would be "even weaker than
Cantor's theorem" (p. 423). Section 5 shows how a small change in the rules for
conditions, the "supplementary rule" (p. 424), does collapse `δ` (Appendix 10),
and gives a criterion for a collapse, a non-denumerable antichain (Appendix 11).
Section 6 shows that Cohen's conditions have only denumerable antichains
(Appendix 12), so "with such a set of conditions, the cardinals are all
maintained" (p. 426), and `|p(ω₀)| ≥ |δ|` is a statement about a genuine
cardinal. Badiou then adds the principle of inexistents: "every cardinal of S(♀)
was already a cardinal of S" (p. 426), with its moral: "A generic procedure can
reveal the errancy of quantity, but it cannot cancel out the being in respect of
which there is quantitative evaluation" (p. 426). The summary of the Meditation
repeats the result: "sets of conditions exist which force, in a generic extension,
the set of parts of ω₀ to surpass any given cardinal of that extension" (p. 428,
item k).

## 2. What was missing

The vendored forcing library proved Cohen's theorem for one cardinal only,
`δ = ω₂` (`cohen_models_not_CH`). Our earlier work (`CohenConditions.lean`,
Appendices 9 to 12) checked the combinatorics for arbitrary `δ`, but from the
outside: a generic part over the dominations yields `δ` different parts of `ω₀`.
It did not say, inside `S(♀)`, that `δ` is still a cardinal and injects into the
set of parts of `ω₀` there. Since Badiou asks for "an arbitrary cardinal", `ω₂`
alone is a special case, and the "every cardinal of `S(♀)` was already a cardinal
of `S`" half of the principle of inexistents also lacked its converse, which needs
the fact that the extension adds no ordinal.

## 3. What Lean checks

**The library, parametrized by `δ`.** Nothing in the library's proof uses more than
"`δ` is a cardinal above `ω₁`", so the Cohen file is now stated for an arbitrary
`δ`: `cohenPosetAt δ` (finite partial functions `δ × ω ⇀ 2`), `cohenPosetAt_ccc δ`
(the countable chain condition, from the library's Δ-system lemma, for any `δ`), and

* `cohenAt_models_not_CH`: for a cardinal `δ` of `S` with `ω₁ ∈ δ` and any generic
  part `♀` of `cohenPosetAt δ`, the image of `δ` is a cardinal of `S(♀)`, there is a
  one-to-one map from it into the set of parts of `ω₀` of `S(♀)`, and `S(♀) ⊨ ¬CH`.

The proof is the library's, with `ω₂` replaced by `δ`. The ccc keeps every cardinal
from `ω₁` on. The generic part defines `γ ↦ {n / ⟨⟨γ,n⟩,1⟩ ∈ some p ∈ ♀}`, which is
one-to-one because, for `γ ≠ γ'`, the conditions that give a fresh `n` the value 1
at `γ` and 0 at `γ'` are dense (Badiou's `D_{γ₁γ₂}`, p. 472). Since `ω₁ ∈ δ`, the
set of parts of `ω₀` then has at least `ω₂` elements, so CH fails. The old names
(`cohenPoset`, `cohen_models_not_CH`, the case `δ = ω₂`) are kept as
specializations. The mathematics is Chucheng Xiang's; the parametrization is the
only change we made to his file, and `ZFCForcing/README.md` records it.

**Badiou's statements (`Subject.lean`).**

* `errancy_of_excess_any`: for every cardinal `δ` of a denumerable situation `S`
  (a countable model of ZFC) with `ω₁ ∈ δ`, there is a generic part for Cohen's
  conditions over `δ` such that in `S(♀)`, `δ` is still a cardinal,
  `|δ| ≤ |p(ω₀)|`, and CH is false. This is section 4 with the worry of section 5
  settled, in Badiou's order: `δ` first, then the extension.
* `cohenAt_maintains_cardinals`: "the cardinals are all maintained" (p. 426), for
  conditions over any `δ`. Every cardinal of `S` from `ω₁` on is a cardinal of
  `S(♀)`. (The smaller ones, finite and `ω₀`, are absolute: "ω₀ is an absolute
  cardinal", p. 423. That is not separately checked.)
* `cardinals_of_extension`: every cardinal of `S(♀)` is the image of a cardinal of
  `S`. The earlier `principle_of_inexistents` says that an image that is a cardinal
  of `S(♀)` was a cardinal of `S`. The new theorem adds that nothing else can be a
  cardinal of `S(♀)`, because an element of `S(♀)` that is an ordinal is already
  an image (`ordinals_exactly`).
* `errancy_of_excess_surpass`: the strict version. For every cardinal `δ ≥ ω₁` of
  `S` there is an extension (Cohen's conditions over the next cardinal `δ⁺`) in
  which `δ` is still a cardinal and `|δ| < |p(ω₀)|`.
* `no_extension_surpasses_every_cardinal` (with `exists_cardinal_not_le_parts`):
  in every situation some cardinal has no one-to-one map into the set of parts of
  `ω₀`. Take the cardinality `c` of that set and its successor cardinal `c⁺`.

All of these depend only on `propext`, `Classical.choice`, `Quot.sound`. The
countability of `S` is used only to obtain the generic part, as in Badiou's own
remark that "for the ontologist (thus, from the outside), if the situation is
denumerable, there exists a generic part" (p. 427, item d).

## 4. What it means

**Badiou's claim is true, in the order of section 4.** For every cardinal `δ` of
the situation, given in advance, there is an extension where the quantity of the
state is at least `δ`, `δ` is still a cardinal, and the continuum hypothesis is
false. The excess of the state has no bound that the situation can name.

**The summary on p. 428 cannot be read literally.** "To surpass any given cardinal
of that extension" would, with the quantifiers in the order written (one extension,
then all of its cardinals), say that a single set of conditions makes the set of
parts of `ω₀` exceed every cardinal of the extension. That is false in every
situation, as `no_extension_surpasses_every_cardinal` shows: the set of parts of
`ω₀` is a set, it has a cardinality `c`, and `c⁺` is a cardinal it does not reach.
Badiou's own section 4 has the right order ("given in advance"). The philosophical
point survives and is sharper: in each extension the state *has* a definite
measure, a cardinal of that extension; what errs is that this measure is not fixed
by `S`. For each bound that `S` can name, some extension puts the measure above it.
Errancy is "without any fixed measure" (p. 426), not "infinitely large".

**What is proved is a lower bound, not a value.** Badiou claims that the set of
parts "can surpass" any cardinal, never that it can take any prescribed value, and
rightly: the value of the continuum cannot have countable cofinality (König), so,
for instance, it can never be `ℵ_ω`. The place where he is too loose about this
is his statement of Easton's theorem in Meditation 26 (pp. 279 to 280; Finding C
of `paper/notes/being-and-event.md`). Here, in Meditation 36, he is accurate.

**The strict inequality is a small slip.** On p. 424 Badiou writes "the conclusion
|p(ω₀)| > |δ| possesses the full sense of the veridical errancy of statist
excess", with a strict sign, while pp. 422, 423 and 425 (and Appendix 9) prove
`≥`. The construction gives `≥` for `δ`. Strictness is obtained by applying it to
the next cardinal `δ⁺`, which is also maintained (`errancy_of_excess_surpass`).

**Rigid cardinals, errant quantity.** With `cardinals_of_extension` and
`cohenAt_maintains_cardinals` the cardinals of `S(♀)` are exactly the images of the
cardinals of `S` (from `ω₁` on, all of them). Together with "no new ordinal"
(`forcing-ordinals.md`), Cohen's extension changes neither the natural multiples
nor the list of cardinals. What changes is where the state sits in that list: which
cardinal `|p(ω₀)|` is. This is the precise form of Badiou's sentence that a generic
procedure "can reveal the errancy of quantity, but it cannot cancel out the being in
respect of which there is quantitative evaluation" (p. 426): the being of quantity
(the cardinals, as multiples) is untouched, and the evaluation of the state against
it is errant.

## Proposed finding for `paper.md` (the editor decides the number)

* **Meditation 36's central claim holds for every cardinal `δ > ω₁`, and the
  extension keeps the cardinals of `S` and adds none; two small slips** (pp. 420
  to 428). Lean proves, inside the extension, that for every cardinal `δ` of a
  denumerable situation some generic part of Cohen's conditions over `δ` keeps `δ`
  a cardinal, injects it into the set of parts of `ω₀`, and falsifies CH
  (`errancy_of_excess_any`), that every cardinal of `S` from `ω₁` on is maintained
  (`cohenAt_maintains_cardinals`), and that every cardinal of the extension comes
  from `S` (`cardinals_of_extension`). The summary's "any given cardinal of that
  extension" (p. 428, item k) has its quantifiers the wrong way round (no extension
  exceeds all its own cardinals, `no_extension_surpasses_every_cardinal`); section 4's
  "given in advance" is the correct order. P. 424 prints `|p(ω₀)| > |δ|` where
  the construction proves `≥`; the strict form follows from the next cardinal
  (`errancy_of_excess_surpass`).
