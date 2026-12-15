*Folded into paper.md, Section 15 (Findings 26–31) and the correction in 14.3 (2026-12-15).*

# Book I: the formal theory of the subject

*Notes for the paper editor. Lean files: `LogicsOfWorlds/BookI/Matheme.lean`,
`Semantics.lean`, `Present.lean`, `Traces.lean`. Everything below compiles with
no `sorry`; `#print axioms` shows only `propext`, `Classical.choice` and
`Quot.sound`. Page numbers are to the Continuum translation (2009).*

## 1. What Badiou is doing in Book I

Book I comes first in *Logics of Worlds* but presupposes everything after it.
Badiou says so at the outset: "The intellectual strategy that governs Book I
is the following: to show from the outset that which is only fully
intelligible at the end" (p. 45). Its subject is the subject, and its claim is
that the subject can be described before we know what a world, an object or a
body is, because "the theory of the subject is essentially formal" (p. 46):

> "The fact that the theory of the subject is formal means that 'subject'
> designates a system of forms and operations. The material support of this
> system is a body, and the production of this ensemble—the formalism borne
> by a body—is either a truth (faithful subject), a denial of truth (reactive
> subject) or an occultation of truth (obscure subject)." (p. 47)

The theory takes two things as given: an event that has left a trace, written
`ε`, and a body issued from the event, written `C` (p. 49–50). Under those
conditions it is "a theory of operations (figures) and destinations (acts)"
(p. 50).

### 1.1 The letters and the operations

There are three letters: the trace `ε`, the body `C`, and the present `π`.
The present is introduced with the slave revolt of Spartacus as the running
example:

> "We will call present, and write `π`, the set of consequences of the
> evental trace, as realized by the successive treatment of points." (p. 52)

A *point* is a binary decision the situation imposes ("Is it really necessary
to march south, or to attack Rome?", p. 51). The body is never wholly in the
present: it is divided between an organ fit for the point at hand and an inert
remainder, and this division is marked by *erasure*: "under its subjectivated
form, the body is therefore inscribed as `¢`" (p. 53).

The operations are the bar of subordination `—`, erasure `/`, consequence `⇒`,
negation `¬` and extinction `=` (p. 62, and Statement 7 on p. 570). The bar is
written like a fraction: what is above dominates, what is below is
subordinated.

### 1.2 The three figures

**Faithful subject** (p. 53):

```
ε
─ ⇒ π
¢
```

"A divided (and new) body becomes, under the bar, something like the active
unconscious of a trace of the event—an activity which, by exploring the
consequences of what has happened, engenders the expansion of the present"
(p. 53). Badiou insists that the subject is "not contained in any of the
letters of its matheme, but … it is the formula as a whole" (p. 53).

**Reactive subject** (p. 56). The conservative slave, the *nouveaux
philosophes*, Furet. Reaction is not the old resisting the new: "every reactive
disposition is the contemporary of the present to which it reacts" (p. 54). It
negates the trace, and what it produces is an "extinguished present", "a
present 'a little less worse' than the past" (p. 55), written `π̶`:

```
¬ε
───────── ⇒ π̶
ε
─ ⇒ π
¢
```

"When the law of the negation of any trace of the event imposes itself, the
form of the faithful subject passes under the bar, and the production of the
present exposes its deletion" (p. 56).

**Obscure subject** (p. 60). The patrician, the Vendean bishop, generic
fascism. It invokes "a full and pure transcendent Body, an ahistorical or
anti-evental body (City, God, Race…)" (p. 59–60):

```
C ⇒ (¬ε ⇒ ¬¢)
─────────────
      π
```

"It is the present itself that falls under the bar" (p. 59).

### 1.3 Destinations and resurrection

The *destination* of a figure is what it does to the present: "The faithful
subject organizes its production, the reactive subject its denial (in the
guise of its deletion) and the obscure subject its occultation (the passage
under the bar)" (p. 62). These come in "a certain order (production → denial
→ occultation)": "it is not because there is reaction that there is
revolution, it is because there is revolution that there is reaction" (p. 62),
and "the denial of the present supposes its production, and its occultation
supposes a formula of denial" (p. 63).

A fourth destination, *resurrection*, takes the subject across worlds:
Spartacus, Toussaint-Louverture as "the black Spartacus", the Spartakists of
1919. "A resurrection presupposes a new world, which generates the context for
a new event, a new trace, a new body" (p. 65). "That which suspends the
consequences of a truth cannot simply amount to a change in the rules of
appearing. An act is needed, of denial or occultation" (p. 66).

### 1.4 The typology

Section 8 crosses the figures with the four truth procedures (Table 1.1,
p. 77; Table 1.2, p. 78) and gives the evental trace of each procedure as a
formula: politics `ε ⇒ (St(A) = α)` (p. 72), art `¬f ⇒ f` (p. 73), love: the
world is `m ⊥ f`, "there is no relation between the sexes", and the trace is
"`(∃u)[u ≤ f and u ≤ m]`" (p. 73–74), science `¬l(m) ⇒ l(m)` (p. 75).

### 1.5 How later books say these letters should be read

Badiou calls Book I's formulas "sui generis … we called them mathemes"
(p. 389), and Book I "devoid of a para-mathematical apparatus" (p. 390). But
later books tie the letters to the Greater Logic:

* the trace is "the prior inexistent which, under the effect of the site, has
  taken the maximal value. In the post-evental world, we therefore have
  `Eε = M`" (dictionary, p. 596); Book V calls this "the generic form of the
  evental trace, named `ε` in Book I" (p. 394);
* the body is the set of `x` with `Id(x, ε) = Ex` (p. 484, p. 586);
* the present is "a predicate attributable to consequences: `(π = ε → ( ))`"
  (p. 453), and the dictionary says "A present is the set of consequences in a
  world of an evental trace. These consequences only unfold to the extent that
  a body is capable of holding some points" (p. 592);
* a body treats a point when its efficacious part has an organ (Book VII,
  pp. 488–490).

So Book I can be checked twice: once as the formal language it is on the page,
and once through these later definitions.

## 2. What we formalized

### 2.1 The mathemes as a formal language (`Matheme.lean`)

The mathemes are terms of an inductive type with three letters and five
operations; `faithful`, `reactive`, `obscure`, and Furet's two formulas
(p. 57) are defined exactly as printed. We then define a few syntactic notions
and check Badiou's claims about the formulas. **All of them check out.**

* **Dominant instance and unconscious.** Take the *principal bar* of a formula
  to be the first bar reached from the top. What is over it is the *dominant
  instance*, what is under it the *unconscious*. Then (`faithful_unconscious`,
  `reactive_unconscious`, `obscure_unconscious`): the faithful subject's
  unconscious is the erased body `¢` ("under the bar, something like the active
  unconscious of a trace", p. 53); the reactive subject's dominant instance is
  `¬ε` ("the 'no to the event' … is the dominant instance (over the bar)",
  p. 55) and its unconscious is the whole faithful matheme ("the form of the
  faithful subject nonetheless remains the unconscious of the reactive
  subject", p. 56); the obscure subject's unconscious is `π` ("it is the present
  which is directly its unconscious", p. 61). One definition reproduces all
  three of Badiou's readings.
* **The double bar.** Counting the bars above each occurrence
  (`body_double_bar`): `¢` is under two bars in the reactive matheme and one in
  the faithful one, matching "it is held under a double bar" (p. 56). In the
  obscure matheme `¢` is under no bar, but is openly negated
  (`obscure_body_unbarred`), and `π` is under one (`obscure_present_barred`).
* **Destinations read off the position of the present** (`destinations`).
  Production: `π` occurs at bar depth 0. Denial: `π̶` occurs at depth 0 and `π`
  only below a bar. Occultation: `π` occurs only below a bar and `π̶` not at all.
  Faithful, reactive and obscure get production, denial and occultation
  respectively.
* **The order production → denial → occultation** (pp. 62–63). Reaction
  contains the whole faithful formula (`faithful_mem_reactive`). Occultation
  contains `¬ε`, the reactive subject's own operator, which fidelity lacks
  (`negTrace_mem`). But occultation contains neither the faithful nor the
  reactive formula, nor even `ε/¢`, although it uses every letter they use
  (`obscure_dearticulates`). This is exactly Badiou's contrast: reaction
  "conserves the form of the faithful subject as its articulated unconscious",
  while the obscure subject "de-articulates in appearing the formal data of
  fidelity" (p. 61). "In order to have `¬ε`, one needs `ε`" (p. 63) holds for
  every decoration in every formula (`decorations_presuppose`).
* **Operations used** (`ops_faithful`, `ops_reactive`, `ops_obscure`). Fidelity
  uses bar, erasure and consequence; reaction uses all five; occultation uses
  all but extinction. So negation and extinction both first appear with
  reaction, as Badiou says of negation ("an operator of negation, of which we
  have yet to make use", p. 55).

**Finding (typo-level): the operation count on p. 49.** The translation says:
"There are four operations: the bar, the consequence (or implication),
erasure (the diagonal bar) and negation. The appearance of a fifth, negation,
is a matter of effects more than of acts." Negation is named twice. Every
other list (p. 62, p. 71, p. 453, Statement 7 on p. 570) has five distinct
operations, the fifth being extinction, and the formalization needs all five.
(The dictionary entry "Subjective formalism", p. 595, lists only four,
omitting extinction.)

### 2.2 The present as a predicate (`Semantics.lean`)

Take an event in the sense of `BookV.Change` (two indexings of the same
multiple, before and after) and let the trace be the former inexistent, so
`Eε = M` after the event (`trace_max`). Book V defines the consequence of `a`
for `b` as the degree `Ea ⇒ Eb` (p. 370, p. 392). Reading p. 453 literally, the
present is the predicate `π(x) = (Eε ⇒ Ex)`.

* **Incorporation is the production of consequences.** `x` belongs to the body
  iff `Id(x, ε) = π(x)` (`mem_body_iff_conseq`). This is a precise version of
  Badiou's "a subordination of the body to the trace, but solely in view of an
  incorporation into the present, which can also be understood as a production
  of consequences" (p. 52). Checks out.
* **Finding: the present as a predicate is just existence.** Because `Eε = M`,
  `π(x) = Ex` for every `x` (`presentDeg_eq_E`). The formula `π = ε → ( )`
  therefore does not depend on the subject at all. Every element that exists
  after the event is a "consequence of the trace" to exactly the degree it
  exists, whether or not it is incorporated. In the event `BookV.NoDeath` the
  site itself is maximally a consequence but outside the body
  (`NoDeath.site_present_not_body`). So p. 453's formula cannot be the present
  Badiou means; the point-based definition (p. 52, p. 592) is needed, and that
  is the one used below.

### 2.3 What `⇒` and `¬` can mean (`Semantics.lean`)

Interpret a matheme in a transcendental `T`: letters go to degrees, `⇒` is
dependence (Heyting implication) and `¬` is the reverse (Heyting complement),
as in Books II and V. Bar, erasure and extinction have no counterpart in the
Greater Logic, so we leave them as **arbitrary** functions; the results below
hold whatever they are.

* **Finding: after the event, the negation of the trace is empty.** If `ε` has
  value `M`, every formula `¬ε ⇒ X` has value `M`, for every `X`
  (`eval_negTrace_imp`). Hence the obscure subject's dominant statement
  `C ⇒ (¬ε ⇒ ¬¢)` is true *ex falso* (`obscure_dominant_top`), the obscure
  matheme's value does not depend on the full body `C` at all
  (`obscure_eval`, `obscure_indep_body`), and both of Furet's formulas,
  `¬ε ⇒ π` and `¬ε ⇒ π̶`, are maximally true (`furet_top`). In the reactive
  matheme the dominant `¬ε` is worth `µ` (`reactive_eval`).
* **Before the event the same formulas have content**: there `¬ε ⇒ X` is worth
  exactly `X` (`eval_negTrace_imp_before`, `negTrace_before`).

*Implication.* The reactive and obscure figures cannot be read with the Greater
Logic's own connectives inside the world the event produced: their central
operation, the negation of the trace, evaluates to nothing there. They make
sense only if the negation is read from the *old* indexing, as a refusal of
the passage that Book V describes (compare Finding 12 on the event as a pair
of indexings). That fits Badiou's prose remarkably well: the reactive subject
"pretends that the present `π` can be obtained without `ε`" (p. 57), and the
obscure subject's full Body is a "fictive transcendent body" (p. 61). In the
formal semantics the full Body is fictive in a precise sense: changing it
changes nothing. But it also shows that Book I's `⇒` and `¬` are not simply
the Greater Logic's `⇒` and `¬`, which Badiou concedes when he calls the
mathemes "sui generis" (p. 389).

*Element-level reading of the reactive bar.* The dictionary defines the
reactive subject by "the imposition on the body of the faithful subject of a
subordination to the negation of the evental trace" (p. 595). If subordination
is the order `<` and the negation of the trace is any inexistent element, then
everything subordinated to it inexists (`inexistent_of_le_inexistent`). So read
element-wise, reaction already destroys the body, which is what Badiou
reserves for the obscure subject (`¬¢`). The difference between denial and
destruction is not visible at this level.

### 2.4 The present as the set of treated points (`Present.lean`)

This is the main result of the Book I formalization.

Book VII makes "treating a point" precise. For a point `φ`, the efficacious
part is `C_φ = {x ∈ C_ε | x ≠ ε, φ(Ex) = 1}`; there are three cases (p. 489):
"Only `ε` affirms the point. The efficacious part `C_φ` is empty; the point `φ`
is not treated"; `C_φ` is nonempty but its envelope is `ε` (the part is
"dispersed or inorganic", p. 488); or there is an organ, an envelope distinct
from `ε`, and the point is treated. `Body.lean` repaired "distinct from `ε`" to
"prescribes a different atom" (Finding 18).

* **Finding: the repaired `TreatsPoint` omits case 1.** With an empty
  efficacious part, any inexistent element is an envelope of the empty set and
  prescribes an atom different from `ε`'s, so `TreatsPoint` holds vacuously.
  `treatsPoint_vacuous` exhibits this in the world after the swap event of
  Book V. We define `Treats` = nonempty efficacious part and `TreatsPoint`,
  which follows Badiou's three cases, and the present of an event as the set of
  points its body treats (`present`, p. 52, p. 592).

* **Lemma: under the postulate, the body contains every degree.** If the
  object obeys the postulate of materialism and `Eε = M`, then for every degree
  `p` there is an incorporated element of existence exactly `p`
  (`exists_body_elem`): it is the element that prescribes the localization
  `ε ⌠ p`, which the postulate makes real.

* **Theorem: whether a body treats a point depends only on the transcendental
  and the point.** Call a point *treatable* if some non-maximal degree affirms
  it and the supremum of all non-maximal degrees that affirm it is not `M`. In
  any materialist object with `Eε = M`, a treated point is treatable
  (`treatable_of_treats`); conversely, if the object has no "clones" of `ε`
  (elements of the body other than `ε` that exist maximally), every treatable
  point is treated (`treats_of_treatable`). Under the strict postulate there
  are no clones (`no_clone_of_strict`), so there the body treats `φ` iff `φ`
  is treatable (`treats_iff_of_strict`). The condition mentions neither the
  body, nor the site, nor the trace.

* **Corollary: the present does not depend on the body.** Any two events over
  the same transcendental whose post-evental worlds obey the strict postulate
  have the same present (`present_eq`, `present_indep`). The hypotheses are
  satisfiable over every `T`: the transcendental, appearing in itself with
  `Id(p, q) = p ∩ q`, obeys the strict postulate (`canonical_strict`,
  `canonical_treats_iff`).

* **Examples.** In a classical two-valued world no materialist body treats any
  point (`classical_not_treats`): such worlds are always "inactive". In the
  Boolean world `𝒫({0,1,2})`, the genuine Book VI point "contains 0" (p. 441)
  is never treated (`Powerset3.isPoint`, `Powerset3.not_treats`): its
  affirmations `{0,1}` and `{0,2}` are each non-maximal, but together they
  cover everything, so the efficacious part always synthesizes into the trace
  and is "dispersed or inorganic". In the three-element chain `0 < 1 < 2`, the
  point "at least 1" is treated by every strict post-evental body
  (`Chain3.treats`).

*What this contradicts.* Book I says that as the body grows its capacity to
treat points grows: "the greater the number of escaped slaves, the more the
Spartacus-subject amplifies and changes in kind, and the more its capacity to
treat multiple points increases" (p. 52). Under the postulate of materialism,
which Book VII assumes, this is false: the body already contains an element of
every degree, and the set of treated points is fixed by `T`. Likewise, of the
five conditions Book VII lists for a truth (p. 490–491), the third ("there
must exist enough elements of the site which are incorporated") and the fourth
("there must exist elements `x` other than `ε` that decide `φ`") are automatic
under the postulate whenever `T` has a non-maximal degree affirming `φ`, and
the fifth (an organ) is a property of `T` and `φ` alone.

*Implications.* This puts the whole weight of the subject's efficacy on the
transcendental. Badiou's rhetoric of the body (organization, discipline,
"specialized detachments", p. 52) has no formal counterpart under the
postulate: two bodies in worlds with the same transcendental treat the same
points. Either the postulate must be weakened (Veilahti's split of the
postulate, already on the project's list, is the natural test), or the
definition of the body must be changed so that it is not automatically
"saturated" by localizations of `ε`, or one accepts that what a body *can* do
is decided by the world and Book I's growth claim describes something the
formalism does not capture (for instance the passage between worlds as more
elements come to exist). The result also sharpens Badiou's remark that truths
are "rather rare" (p. 491): in Boolean powerset worlds with three or more
atoms, a principal point is never treated by any materialist body.

### 2.5 The traces of the truth procedures (`Traces.lean`)

The traces in the typology are written with Greater-Logic signs, so we can ask
what they say. In each case, **inside one world the trace is either impossible
or empty, and across an event it is Book V's absolutization of an
inexistent.** This extends Finding 12 from the event to the traces.

* **Art and science, `¬f ⇒ f`.** Inside one world the trace holds iff `¬f = µ`
  (`art_trace_iff`). In a Boolean world that means `f = M`
  (`art_trace_boolean`); in a chain it holds of every `f` that exists at all
  (`art_trace_linear`, `art_trace_chain3`), so it marks nothing. Read across
  an event, with `¬f` evaluated before and `f` after, the trace of a formerly
  inexistent `f` says exactly that `f` now exists maximally (`art_trace_inex`),
  and for the site's proper inexistent it is equivalent to the event itself
  (`art_trace_isEvent`). Badiou remarks on "the spectacular isomorphism
  between their evental traces" (p. 75) of art and science; the formalization
  shows both are the generic trace of Book V.
* **Love.** If `m` and `f` are absolutely different, `Id(m, f) = µ`, then any
  `u` with `u < m` and `u < f` inexists (`love_lower_inexists`), and if both
  sexes exist there is no `u` with `m < u` and `f < u`
  (`love_upper_incompatible`). With degrees instead of elements, the lower
  reading forces `u = µ` and the upper reading is satisfied trivially by `M`
  (`love_degrees`). Across an event, an existing `u` under both makes `m` and
  `f` identical to at least its degree (`love_changes_disjunction`,
  `love_event`): **the encounter abolishes the "no relation" it starts from.**
  Badiou's "there is no relation between the sexes" (p. 73) describes the
  world before the encounter only.
* **Finding (textual): two versions of the amorous trace.** The text gives
  `(∃u)[u ≤ f and u ≤ m]` (p. 74); Table 1.1 gives `(∃u)[m ≤ u and f ≤ u]`
  (p. 77). These are the lower and upper readings above, and they are not
  equivalent.

## 3. Where Book I resists formalization

* **Bar, erasure, extinction** have no Greater-Logic counterpart. The syntax
  captures everything Badiou says about their *positions*; the semantics
  leaves them free, and the main semantic results are proved for every choice
  of them. What they mean is not determined by the text.
* **Resurrection** needs two worlds, a relation between their truths, and the
  claim that "every truth is eternal" (p. 66). The project has no notion of a
  truth as a generic subset (that is *Being and Event*), nor of morphisms
  between worlds with different transcendentals, so resurrection is left
  informal. The destination schema itself (p. 67) is a diagram, not a claim.
* **The political trace** `ε ⇒ (St(A) = α)` fixes "the errant superpower of the
  state" (p. 72), which in *Being and Event* is the undetermined excess of
  `|𝒫(A)|` over `|A|` (Easton's theorem). Formalizing it would need forcing,
  which is out of scope.
* **Affects, names and the twenty concepts** of Tables 1.1 and 1.2 are a
  classification, not a theory; there is nothing to prove.

## 4. Summary of new findings

| Finding | Where | Severity |
|---|---|---|
| The operation list names negation twice; the fifth operation is extinction | p. 49 | Typo-level |
| The present as a predicate, `π = ε → ( )`, is just existence after the event; it does not track incorporation | p. 453 | Real gap in a definition; the point-based definition must be used |
| With the Greater Logic's `⇒` and `¬`, every `¬ε ⇒ X` is maximal after the event; the obscure matheme does not depend on the full body, and Furet's formulas are valid *ex falso* | pp. 57, 60 | Book I's connectives are not the Greater Logic's; negation of the trace only has content before the event |
| The repaired `TreatsPoint` of `Body.lean` holds vacuously when the efficacious part is empty; Badiou's case 1 requires nonemptiness | p. 489 | Gap in the project's own repair; fixed in `BookI.Treats` |
| Under the (strict) postulate, whether a body treats a point depends only on `T` and the point; the present is independent of the body, contradicting p. 52; Book VII's conditions 3–4 are automatic | pp. 52, 490 | Substantive: the body plays no formal role in the subject's efficacy |
| Classical two-valued worlds are always inactive; in `𝒫({0,1,2})` a principal point is never treated | p. 490 | Consequence of the above |
| Inside one world, the traces of art, science and love are impossible or empty; across an event they are Book V's absolutization; the amorous encounter abolishes `m ⊥ f` | pp. 73–77 | Extends Finding 12 to the typology |
| The amorous trace is `u ≤ m, f` in the text and `m, f ≤ u` in Table 1.1 | pp. 74, 77 | Textual inconsistency |

## 5. Map from the text to the Lean code

| Badiou | Page | Lean |
|---|---|---|
| Letters, operations | 49, 62, 570 | `BookI.Letter`, `BookI.Op`, `Matheme` |
| Faithful, reactive, obscure mathemes | 53, 56, 60 | `Matheme.faithful`, `reactive`, `obscure` |
| Furet's formulas | 57 | `Matheme.furet`, `furet'` |
| Dominant instance, unconscious | 53, 55–56, 61 | `dominant`, `unconscious`, `*_unconscious` |
| Double bar | 56 | `body_double_bar` |
| Destinations | 62, 570 | `destination`, `destinations` |
| Production → denial → occultation | 62–63 | `faithful_mem_reactive`, `negTrace_mem`, `obscure_dearticulates`, `decorations_presuppose` |
| Trace `Eε = M` | 394, 596 | `trace`, `trace_max` |
| Present `π = ε → ( )` | 453 | `presentDeg`, `presentDeg_eq_E` |
| Incorporation as production of consequences | 52, 586 | `mem_body_iff_conseq` |
| Degree semantics, negation of the trace | 55–60 | `Interp`, `eval`, `eval_negTrace_imp`, `obscure_indep_body`, `furet_top` |
| Treating a point, three cases | 488–489 | `Treats`, `treatsPoint_vacuous` |
| Present as treated points | 52, 592 | `present`, `present_eq`, `present_indep` |
| Body contains every degree | — | `exists_body_elem` |
| Treatment depends only on `T` and `φ` | — | `Treatable`, `treats_iff_of_strict` |
| Conditions for a truth | 490–491 | `classical_not_treats`, `Powerset3.not_treats`, `Chain3.treats` |
| Traces of art and science | 73, 75 | `art_trace_iff`, `art_trace_inex`, `art_trace_isEvent` |
| Trace of love | 73–74, 77 | `love_lower_inexists`, `love_upper_incompatible`, `love_event` |
