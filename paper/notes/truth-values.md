*Folded into paper.md, Section 11.5, with edits to Sections 4.4, 11.4, 19.1 and Appendix A (2026-12-15).*

# Note for the editor: the object of truth values of a world is its transcendental

File: `LogicsOfWorlds/TruthValues.lean`, building on `FrameSite.lean` (the
site of territories), `WorldTopos.lean` (a world up to atoms is the topos of
sheaves on `T`) and `Completion.lean` (every sheaf comes from an object). It
compiles with no `sorry`, and every theorem below depends only on Lean's
three standard axioms.

Suggested place in the paper: Section 11.4, where the paper currently says
that the object of truth values is the transcendental, "a standard fact, not
yet formalized here"; Section 19.1, item 2, which lists it as open; and
Section 4.4, which already reads the transcendental as "a logic". It could
also become a short Section 11.5. Section 6 below lists the edits.

## 1. What Badiou says

Book II, Section 4 ("Greater Logic and Ordinary Logic") opens with a thesis
about logic itself:

> "for a given world, logic in its usual sense—that is the formal calculus
> of propositions and predicates—receives its truth-values and the meaning
> of its operators from the transcendental of that world alone." (p. 173)

> "There is no logic but the logics of worlds." (p. 173)

He then assigns values. A statement `P(a)` about a named apparent `a` gets
a degree of `T`:

> "If P(a) is true, we will assign it the value M (the maximum in T). [...]
> If P(a) is false, we will assign it the value µ (the minimum in T)."
> (p. 176)

Degrees in between are intermediate values ("a strong possibility of being
true", p. 176). Each connective is a transcendental operation:

> "the connector 'and' is represented by the conjunction, the existential
> quantifier by the envelope (in its complete sense), negation by the
> reverse, implication by dependence, and the connector 'or' by the
> envelope (of two degrees) or union." (p. 175)

For "and" he gives the reason: "it is entirely reasonable to interpret the
value of [P(a) and Q(b)] as being, in the transcendental, the conjunction of
the presumed values of P(a) and Q(b)" (p. 176). Dependence is defined in
Book II, Section 3:

> "the dependence of a degree q with regard to a degree p is the envelope of
> all the degrees t such that t ∩ p ≤ q. We will write the dependence of q
> with regard to p as p ⇒ q." (p. 171)

Badiou knows that this section is informal. He calls it a "semi-formal
exposition" (p. 175) and ends it by deferring to "the absolutely general and
non-naïve presentation of these kinds of things" (p. 181). In the notes he
names the mathematics he has in mind:

> "This fragment has a mathematical name: the theory of Ω-sets. Ω designates
> a complete Heyting algebra which is used to measure the degree of equality
> between two elements of a set. [...] I transcribe Ω into T (for
> transcendental)." (p. 537)

## 2. The question

A topos has its own logic, and that logic has a definite home: the
**subobject classifier** `Ω`. A subobject `F ⊆ G` plays the role of a
predicate on `G`. It corresponds to exactly one map `χ_F : G → Ω`, and
`χ_F(x)` is the truth value of "x belongs to F". The *global* truth values
are the maps `1 → Ω`, or equivalently the subobjects of the terminal object
`1`. The connectives are operations on `Ω`, and the internal logic of the
topos is the logic they make.

Section 11 of the paper shows that a world, taken up to atoms, is the topos
of sheaves on its transcendental. So Badiou's thesis on p. 173 becomes a
definite mathematical question: **is the `Ω` of a world's topos its
transcendental `T`?**

The answer is not true by definition. Mathlib builds `Ω` for any site, and
its construction never mentions the degrees of `T`: over a degree `p`, its
elements are the *closed sieves* on `p`, families of arrows into `p` with a
closure property. That these are the degrees below `p` is a theorem about
the topology of territories, and it uses Badiou's distributivity axiom.

## 3. What is proved

**The transcendental is a sheaf** (`transcendentalSheaf`). Over a degree
`p`, its sections are the degrees `q ≤ p`. Restricting a section to a
smaller degree `r` means taking the conjunction `q ∩ r`. Locality and gluing
both come from distributivity, `p ∩ ΣB = Σ{p ∩ b | b ∈ B}` (p. 167): a family
of local degrees `q_i ≤ r_i` that agree on overlaps glues to its envelope
`Σ q_i`.

**Closed sieves are degrees** (`closedSieveEquiv`). A sieve on `p` is a set
`S` of degrees below `p` that is closed downwards. It is *closed* when it
contains every degree `r` that it covers, that is, every `r` that is the
envelope of members of `S` lying below `r`. For the topology of territories,
`S` is closed exactly when `S` consists of all the degrees below its own
envelope `ΣS` (`degreeSieve_envelope`). The step that needs the frame law is
`mem_iff_of_isClosed`: if `r ≤ ΣS`, then `r = r ∩ ΣS = Σ{r ∩ s | s ∈ S}`,
which displays `r` as covered by members of `S`.

**Mathlib's `Ω` is the transcendental** (`transcendentalIso`, `omegaIso`).
The bijections of the previous step fit together into an isomorphism of
sheaves between Mathlib's `Sheaf.Ω` and `transcendentalSheaf`: cutting a
closed sieve down to a smaller degree `r` corresponds to `q ↦ q ∩ r`.
Mathlib's map `truth : 1 → Ω`, which picks the maximal sieve, becomes the map
that picks over each `p` the degree `p` itself (`truth_comp_omegaIso`).
**Truth is the maximum**, Badiou's `M`, taken locally: inside a region `p`
the largest available degree is `p`.

**The transcendental is a subobject classifier** (`transcendentalClassifier`).
Replacing Mathlib's `Ω` by the transcendental sheaf gives a subobject
classifier of the topos whose object of truth values is `T` itself. Its
characteristic maps have the meaning Badiou gives to values on p. 176:

* `le_χ_iff`: for a subsheaf `F ⊆ G` and a section `x` of `G` over `p`, the
  truth value `χ_F(x)` is the **largest degree to which `x` belongs to `F`**:
  for `r ≤ p`, the restriction of `x` to `r` lies in `F` exactly when
  `r ≤ χ_F(x)`;
* `χ_eq_top_iff`: `χ_F(x)` is the maximum `p` exactly when `x` lies in `F`
  ("true"). By `le_χ_iff`, it is `µ` exactly when no part of `x` of nonzero
  degree lies in `F` ("false"). A value in between is an intermediate value:
  "true up to degree `r`";
* `χ_inter`: if `P` is the intersection of two subsheaves `F₁` and `F₂`
  (their pullback), then `χ_P(x) = χ_F₁(x) ∩ χ_F₂(x)`. **"And" is
  conjunction**, as p. 176 says.

**Global truth values are the degrees of `T`** (`globalTruthValues`,
`subobjectTerminalEquiv`). The maps from the terminal sheaf to the
transcendental sheaf correspond exactly to the degrees of `T` (such a map is
determined by its value over the maximum `M`, and every degree occurs). So
do the subobjects of the terminal object. The world's truth values come
"from the transcendental of that world alone".

**The object of truth values, in Badiou's own terms** (`World.truthValues`,
`World.truthClassifier`). The sheaf can be turned back into an object of the
world, by the construction of `Completion.lean`. The world, as a category,
has a subobject classifier whose object of truth values is exactly this
object (`World.truthClassifier_Ω`, which holds by definition). It looks as
follows.

* Its elements are the pairs `(p, q)` with `q ≤ p`: the degree `q` taken in
  the region `p`.
* The existence of `(p, q)` is `p` (`transcendentalSheaf_E`).
* Identity is `Id((p, q), (p', q')) = p ∩ p' ∩ (q ⇒ q') ∩ (q' ⇒ q)`
  (`transcendentalSheaf_Id`). Two truth values are identical on their common
  region, and there exactly as far as **each depends on the other**.
* The elements that exist maximally are the pairs `(M, q)`, one for each
  degree `q` of `T` (`maximalTruthValues`). Between two of them identity is
  just mutual dependence, `(q ⇒ q') ∩ (q' ⇒ q)` (`Id_maximalTruthValues`).

**The bare transcendental is not an object** (`dependenceAppearing`,
`dependenceAppearing_not_materialist`). The obvious candidate for "the
transcendental as an object" is `T` itself with identity given by mutual
dependence. It satisfies Badiou's axioms of symmetry and transitivity for
`Id`, and every degree in it exists maximally. But as soon as `T` has two
distinct degrees it violates the postulate of materialism. The null atom,
the function that is constantly `µ`, is an atom, and no element prescribes
it, because an element prescribing it would have to inexist, and nothing in
`(T, ⇔)` inexists.

## 4. What it means

**The thesis of p. 173 is true, in the strongest sense topos theory
gives it.** Read inside the topos that a world is, logic does receive its
truth values from the transcendental alone: the object of truth values is
the transcendental (Mathlib's `Ω` is isomorphic to it), the global truth
values are its degrees, "true" is the maximum, and "and" is the conjunction.
None of this is imposed by Badiou's definitions; it follows from the fact
that territories are the canonical topology of `T` and from distributivity.

**Badiou's transcription "Ω into T" is exact twice over.** On p. 537, `Ω` is
the Heyting algebra of Fourman and Scott's Ω-sets, the algebra that measures
equality. In topos theory, `Ω` is the object of truth values. For sheaves on
a frame the two coincide, and that is what this file proves for a world: the
algebra Badiou uses to measure identity is also the algebra in which the
world's logic takes its values. Badiou only claims the first sense. He gets
the second for free.

**Identity between truth values is mutual dependence.** Truth values are
themselves among the things that appear in a world, and their identity is
measured like any other: two truth values are identical to the degree that
each depends on the other. Dependence (p. 171) thus does double duty. It is
implication in the logic (p. 175), and, taken both ways, it is identity in
the object of truth values. This is the internal "if and only if".

**The postulate of materialism forces partial and inexistent truth values.**
The bare transcendental `(T, ⇔)` fails Badiou's own postulate, because
nothing in it inexists. The object his theory needs has an element `(p, q)`
for each region `p` and each degree `q` within it, and in particular an
inexistent truth value `(µ, µ)`. This is Book IV's thesis that every object
has an inexistent, holding for the object of truth values itself.

**A refinement of p. 176.** In the topos, the truth value of "x belongs to
F", for a section `x` over `p`, always lies below `p`; and in the
corresponding object of the world, `p` is the existence of `x`
(`FrameSheaf.E_eq`). So a statement about an apparent can be at most as true
as the apparent exists. The informal rules of p. 176 assign `M` to a true
`P(a)` without mentioning the existence of `a`. This is not a mistake on
Badiou's part, since he calls that presentation naive (p. 181), and it agrees
with his own Book III: Ax. α.2 (p. 249) gives `α(x) ≤ Ex` for every atom
`α`. The formal theory makes the bound explicit.

## 5. Caveats

* **Only conjunction is formalized among the operators.** That union,
  dependence and reverse are the internal "or", "implies" and "not" of the
  topos, and that the envelope interprets "there exists", is standard topos
  theory for sheaves on a frame. This file does not prove it: it would need
  the union, implication and negation of subobjects built in the topos and
  computed elementwise, as `χ_inter` does for intersections.
* **`subobjectTerminalEquiv` is a bijection, not yet an order isomorphism.**
  That the order of subobjects of `1` is the order of `T` is true and
  standard, but not proved here.
* **The world's classifier is obtained by transport.** `World.truthClassifier`
  comes from `transcendentalClassifier` along the equivalence
  `World T ≌ Sh(T)`. Its object of truth values is literally
  `World.truthValues`, but its characteristic maps pass through the
  equivalence, so the elementwise theorems (`le_χ_iff`, `χ_eq_top_iff`,
  `χ_inter`) are stated for sheaves.
* As everywhere in Section 11, the world is taken **up to atoms**: relations
  that agree on atoms are identified.

## 6. Suggested edits

* **Section 11.4**, paragraph "What topos theory adds": replace "(a standard
  fact, not yet formalized here)" with a pointer to `TruthValues.lean`, and
  add the identity of truth values (mutual dependence) and the failure of
  `(T, ⇔)` as an object.
* **Section 19.1, item 2**: mark the subobject classifier as done. What
  remains is the other connectives and the quantifiers as internal
  operations, and the order isomorphism `Sub(1) ≅ T`.
* **Section 4.4**: the sentence "each world comes with its own algebra of
  truth values" can now cite p. 173 and the theorem: the algebra is the
  object of truth values of the world's topos.
* **ROADMAP.md**: Finding 30 and the ticked stretch item.
