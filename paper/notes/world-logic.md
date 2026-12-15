*Folded into paper.md, Section 11.5, with edits to Sections 4.4, 10.6, 19.1 and Appendix A (2026-12-15).*

# Note for the editor: the connectives of a world are Badiou's transcendental operations

File: `LogicsOfWorlds/WorldLogic.lean`, building on `TruthValues.lean`
(the world's object of truth values is its transcendental, paper Section
11.5). It compiles with no `sorry`, and every theorem below depends only on
Lean's three standard axioms.

Suggested place in the paper: the last paragraph of Section 11.5, which
currently says that only conjunction is formalized. This note proves
union, dependence and reverse as well, and adds two consequences, one about
the inexistent (Book IV) and one about classical worlds (Book II, Section
5). Section 6 lists the edits.

## 1. What Badiou says

Book II, Section 4 assigns each logical connective to a transcendental
operation (p. 175): "the connector 'and' is represented by the conjunction,
the existential quantifier by the envelope (in its complete sense), negation
by the reverse, implication by dependence, and the connector 'or' by the
envelope (of two degrees) or union." He then justifies each assignment. For
implication:

> "we will pose from the get-go that the value of 'P(a) implies Q(b)' is
> p ⇒ q, if p is the value of P(a) and q that of Q(b). We could say that
> (transcendental) dependence interprets (logical) implication." (p. 177)

For negation, "we will interpret it using the reverse of the value of P(a)"
(p. 177). For "or":

> "We will then pose that when P(a) has the value p and P(b) the value q,
> the value of 'P(a) or P(b)' is Σ{p, q}." (p. 178)

And on excluded middle:

> "the equation p ∪ ¬ p = M is not a transcendental law. This means that we
> cannot take for granted that, in every world, the statement 'P(a) or
> non-P(a)' is true. This is only the case for classical worlds" (p. 178)

## 2. The question

Inside a topos, a property of the elements of an object `G` is a subobject
`A ⊆ G`, and the connectives are operations on subobjects: the
intersection `A ∩ B`, the union `A ∪ B`, the implication `A ⇒ B` (the
largest subobject `C` with `C ∩ A ⊆ B`) and the negation `¬A` (the largest
subobject disjoint from `A`). These are defined categorically, by pullbacks,
images and universal properties, and never mention the transcendental.
Section 11.5 showed that the world's object of truth values is `T`, so that
each subobject `A` has a characteristic map `χ_A` with values in `T`. The
table of p. 175 then becomes a precise claim: **`χ` turns the categorical
connectives into conjunction, union, dependence and reverse.**

## 3. What is proved

**Truth maps** (`TruthMap G`). A truth map on `G` is a morphism from `G` to
the transcendental: it gives each element `x` of `G` existing to degree `p`
(a section over `p`) a degree `φ(x) ≤ p`, compatibly with restriction.
Ordered degree by degree, truth maps form a Heyting algebra
(`TruthMap.instHeytingAlgebra`). Conjunction and union are computed degree
by degree (`inf_val`, `sup_val`). Dependence and reverse are computed degree
by degree **inside the region of the element**: at `x` over `p` they are
`(φ(x) ⇒ ψ(x)) ∩ p` and `¬φ(x) ∩ p` (`himp_val`, `compl_val`). The cut to
`p` is forced. A truth value of `x` cannot exceed `p`, while the plain
dependence `φ(x) ⇒ ψ(x)` is `M` as soon as `φ(x) ≤ ψ(x)`. The lemma
`himp_inf_inf_inf_self` shows that the cut-down dependence is compatible
with restriction, so it really is a truth map.

**Subobjects are ordered exactly like their truth maps**
(`subobjectOrderIso G : Subobject G ≃o TruthMap G`). A subobject goes to its
characteristic map, and `A ⊆ B` holds exactly when `χ_A(x) ≤ χ_B(x)` for
every element `x`. One direction is the reading of `χ` as a degree of
membership. For the other, the proof builds the inclusion of `A` into `B`
element by element: an element of `A` belongs to `A` to the maximal degree,
so it belongs to `B` to the maximal degree, so it lies in `B`.

**The connectives.** Everything else follows from the order isomorphism,
because each connective is determined by the order alone.

* `chiMap_inf`: the intersection (Mathlib's meet of subobjects, a pullback)
  has the **conjunction** of the truth values.
* `chiMap_sup`: the union (Mathlib's join of subobjects, an image) has the
  **union** `Σ{p, q}` of the truth values.
* `le_subobjectHImp_iff`, `chiMap_subobjectHImp`: the implication `A ⇒ B`
  exists, it is the largest subobject whose meet with `A` lies in `B`, and
  its truth value is the **dependence** of the truth value in `B` on the
  truth value in `A`.
* `le_subobjectCompl_iff`, `chiMap_subobjectCompl`: the negation `¬A`
  exists, it is the largest subobject disjoint from `A`, and its truth
  value is the **reverse** of the truth value in `A`.
* `chiMap_top`, `chiMap_bot`: the whole object has the maximum, the least
  subobject the minimum `µ`.
* `connectives_val` collects the four rules, element by element.

**At an inexistent, truth and falsity coincide** (`chiMap_val_of_bot`). If
`x` inexists (it is a section over `µ`), every subobject gives it the value
`µ`. Every statement about it, affirmative or negative, has the value `µ`,
and in its region `µ` is both the minimum and the maximum.

**Classical worlds are exactly the Boolean toposes**
(`excludedMiddle_iff`). Excluded middle `A ∪ ¬A = G` holds for every
subobject `A` of every object `G` exactly when `p ∪ ¬p = M` for every
degree `p`. Even in a classical world, "`P(x)` or not `P(x)`" has the value
`p` for an element existing to degree `p`, its local maximum, and not `M`
(`excludedMiddle_val`).

## 4. What it means

**The table of p. 175 is right, with one precision.** In the world's own
logic each connective is the transcendental operation Badiou assigns to
it: conjunction, union, dependence and reverse. The precision concerns
implication and negation: they are taken inside the region where the
element exists. For an element that exists maximally this is exactly
Badiou's rule. For an element that exists only to degree `p`, "true" means
`p`, and dependence and reverse are cut down to `p`. Badiou's rules on
pp. 176–178 assign values in all of `T` to statements about "a determinate
being-there" `a`, without mentioning how far `a` exists. The topos refines
them by measuring truth relative to existence. Ex falso is an example. If
`P(a) = µ`, Badiou's rule gives "`P(a)` implies `Q(a)`" the value `M`
(p. 177), while the world's logic gives it `E(a)`, the most that anything
can be true of `a`.

**Nothing can be decided about an inexistent.** Under the rules of p. 177,
if "the ivy is red" has value `µ` then "the ivy is not red" has value
`¬µ = M`. That is right when the ivy exists. But apply the same rules to an
inexistent `a`, with every `P(a) = µ`, and every negative statement
"not `P(a)`" comes out maximally true. The world's own logic does not allow
this. At an inexistent, every statement and its negation both take the value
`µ`, which there is both the false and the true. This gives a precise sense
to the nullity of the inexistent of Book IV: in the logic of the world,
nothing at all can be said of it, neither its properties nor their
negations.

**Classical worlds are Boolean toposes.** Badiou's remark on p. 178, that
excluded middle holds only in classical worlds, becomes a theorem in both
directions: the world's logic satisfies excluded middle for every property
of every object exactly when its transcendental is classical. The paper's
Section 4.4 says that classical logic is the special case of a Boolean
transcendental; this is now a statement about the whole topos, not only
about the algebra. Even then, excluded middle holds only to the degree the
element exists.

## 5. Caveats

* **The quantifiers are not formalized.** "There exists" as the envelope
  (p. 175) is the image of a subobject along a projection, and "for all" is
  its dual. Both are standard topos theory but are not proved here.
* **Implication and negation of subobjects** are not defined in Mathlib.
  `subobjectHImp` and `subobjectCompl` are defined from the truth maps, and
  `le_subobjectHImp_iff` and `le_subobjectCompl_iff` prove that they have
  the universal properties of Heyting implication and negation, which
  determine them uniquely.
* **Statements as subobjects.** Badiou's `P(a)` corresponds to evaluating
  `χ_P` at the element `a`. A compound like "`P(a)` and `Q(b)`", about two
  different elements, is in the topos a statement about the pair `(a, b)`
  in a product object. The rules are the same, but products are not treated
  separately here.
* As everywhere in Section 11, the world is taken **up to atoms**.

## 6. Suggested edits

* **Section 11.5**, last paragraph ("Only conjunction among the connectives
  is formalized..."): replace it with the connectives of this note (union,
  dependence and reverse are now proved, with implication and negation cut
  down to the region of the element) and keep only the quantifiers as not
  formalized. Add the inexistent point and the Boolean-topos theorem.
* **Section 4.4**: "classical logic is the special case where it is
  Boolean" can now cite `excludedMiddle_iff`: classical worlds are exactly
  the worlds whose topos is Boolean.
* **Section 10 (the inexistent)** could mention `chiMap_val_of_bot`.
* **Section 19.1, item 2**: what remains is the quantifiers.
* **ROADMAP.md**: Finding 31.
