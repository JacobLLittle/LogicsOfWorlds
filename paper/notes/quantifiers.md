*Folded into paper.md, Section 11.6 (Finding 40), with edits to Sections 2, 19.1 and Appendix A (2026-12-15).*

# Note for the editor: the quantifiers of a world

File: `LogicsOfWorlds/WorldQuantifiers.lean`, building on `TruthValues.lean`
(the world's object of truth values is its transcendental) and
`WorldLogic.lean` (the connectives), both folded into paper Section 11.5. It
compiles with no `sorry`, and every theorem below depends only on Lean's
three standard axioms.

Suggested place in the paper: right after the connectives in Section 11.5
(or a new Section 11.6). The note settles the one item that Section 11.5
still lists as open ("Only the quantifiers remain unformalized"), and item 2
of Section 19.1. The short version: **"there exists" is
exactly Badiou's envelope, but "for all" is not his counter-envelope.** The
topos value of "for every `x`, `P(x)`" is `Π_a (Ea ⇒ P(a))`, and Badiou's
`Π_a P(a)` is `µ` for every property of every object, because the proper
inexistent of the object always counts as a counterexample. Section 6 lists
the edits.

## 1. What Badiou says

Book II, Section 1 announces that "the existential quantifier [is
represented] by the envelope (in its complete sense)" and promises "a
consideration of the universal quantifier which, like the reverse, can be
deduced from originary transcendental operations" (p. 175). Sections 3 and
4 carry this out.

The starting point is a predicate `P` evaluated at the constants `a, b, c,
…` of the language, the names of the things that appear in the world. "These
values form a subset, let's call it A_P, of T" (p. 178). The existential
quantifier takes their envelope:

> "We will therefore pose that the value of 'there exists an x such that
> P(x)' is ΣA_P." (p. 179)

Badiou flags that this is done "in what is still a very informal fashion"
(p. 179). For the universal quantifier he first builds, for any `A ⊆ T`, the
envelope of its lower bounds, which is itself a lower bound: "the largest of
the lower bounds of A. We will write it ΠA" (p. 180). Then:

> "We can therefore argue that the truth-value of ∀x P(x) is set by ΠA_P."
> (p. 181)

He explains why with the autumn world. If `P(a) = µ` for even one constant,
then `ΠA_P = µ`: "a single case (here named by the constant a, the ivy)
counts as an objection to the universal totalization" (p. 181). He concludes
that "the operator Π (the global union, or counter-envelope) is a coherent
interpretation of the universal quantifier" (p. 181). He adds that
relations and nested quantifiers, such as `(∀x)(∃y)(∀z) ℜ(x, y, z)`, bring
"extraordinarily bothersome subtleties of notation … But it can be done"
(pp. 181–182).

Two facts from Book III matter here. Elements of an object have degrees of
existence `Ea = Id(a, a)`, and under the postulate of materialism "every
object possesses, among its elements, an inexistent" (p. 323), the proper
inexistent `Ø_A`, whose "degree of existence is nil and its identity to
every other element of A is also nil" (p. 342).

## 2. The question

Inside a topos, a property of the elements of an object `G` is a subobject
`A ⊆ G`, equivalently a map from `G` to the object of truth values. The
quantifiers are defined without any reference to degrees, by a universal
property (Lawvere's "quantifiers are adjoints"). Given a map `f : G → H`,
pulling a property of `H` back along `f` gives a property of `G`. Then:

* `∃_f A` is the **smallest** property `B` of `H` whose pullback contains
  `A` (the image of `A`);
* `∀_f A` is the **largest** property `B` of `H` whose pullback is contained
  in `A`.

Taking `H = 1`, the terminal object, these are "there exists an `x` in `G`
such that `A(x)`" and "every `x` in `G` satisfies `A(x)`", and their values
are subobjects of `1`, that is (Section 11.5) degrees of `T`. So p. 179 and
p. 181 become two precise claims: the image of `A` in `1` has the degree
`ΣA_P`, and the universal quantification of `A` has the degree `ΠA_P`. The
first is true. The second is false for every object that obeys the
postulate of materialism.

## 3. What is proved

**Quantifiers along a map.** For truth maps (the maps from an object to the
transcendental, `WorldLogic.lean`):

* `TruthMap.precomp f ψ` is substitution, `x ↦ ψ(f x)`, and it is Mathlib's
  pullback of subobjects (`chiMap_pullback`).
* `TruthMap.existsMap f φ` takes at a section `y` of `H` over `p` the
  envelope of the values `φ(x)`, over all sections `x` of `G` that `f` sends
  to a restriction of `y`. It is left adjoint to substitution
  (`existsMap_le_iff`), and Mathlib's image of subobjects,
  `Subobject.exists f`, has exactly this truth map (`chiMap_exists`).
* `TruthMap.forallMap f φ` takes at `y` over `p` the value
  `p ∩ Π (s ⇒ φ(x))`, over the sections `x` over `s` that `f` sends to the
  restriction of `y` to `s`. It is right adjoint to substitution
  (`le_forallMap_iff`), so `subobjectForall f` is right adjoint to pullback
  of subobjects (`le_subobjectForall_iff`, `pullback_forall_gc`).

These hold for any morphism `f`, including the projections of a product,
which is what nested quantifiers over relations are built from. The file
does not spell out a product example.

**Quantifying over a whole object** (`f` = the map to `1`):

* `existsGlobal`: "there exists an `x` such that `A(x)`" has the degree
  `Σ_x χ_A(x)`, over all sections `x` of `G`.
* `forallGlobal`: "every `x` satisfies `A(x)`" has the degree
  `Π_x (Ex ⇒ χ_A(x))`, where `Ex` is the degree over which `x` lives.
* `iInf_val_eq_bot`: the plain greatest lower bound `Π_x χ_A(x)` is `µ`, for
  every `A`. Every sheaf has a section over `µ` (the empty family glues,
  `botSection`), and every truth value there is `µ`.

**In Badiou's own terms.** For an object `(A, Id)` that obeys the postulate
of materialism, the elements of `A` are the constants:

* `propertyEquiv`: the maps from the object to the truth values are exactly
  the assignments `a ↦ P(a) ∈ T` with **`P(a) ≤ Ea`** and
  **`P(a) ∩ Id(a, b) ≤ P(b)`**. A property cannot be truer of `a` than `a`
  exists, and it cannot tell identical elements apart, to the degree that
  they are identical (`eltVal_inf_Id`: `P(a) ∩ Id(a, b) = P(b) ∩ Id(a, b)`).
  Badiou does not state these two conditions on p. 178. The topos forces
  them, and under the postulate nothing else is forced.
* `existsGlobal_property`: "there exists an `x` such that `P(x)`" has the
  value **`Σ_a P(a)`**. This is p. 179 exactly.
* `forallGlobal_property`: "for every `x`, `P(x)`" has the value
  **`Π_a (Ea ⇒ P(a))`**.
* `iInf_property_eq_bot`: Badiou's `ΠA_P = Π_a P(a)` is `µ` for every
  property of every object. The proper inexistent `Ø_A` has `P(Ø_A) ≤ EØ_A
  = µ`. The same holds for any degrees bounded by existence
  (`iInf_eq_bot_of_le_E`).
* `forallGlobal_existence`: existence is itself a property, and "every `x`
  exists" has the value `M` in the topos. On Badiou's reading it has the
  value `µ`.

## 4. What checks out and what does not

**The existential quantifier checks out.** The image of a property, defined
categorically as the left adjoint of pullback, has the value `Σ_a P(a)`, the
envelope of the values at the elements, as p. 179 says. No correction for
existence is needed, because `P(a) ≤ Ea` already. (In the logic of partial
elements one writes `Σ_a (Ea ∩ P(a))`, which is the same thing here.)

**The universal quantifier does not, once elements have degrees of
existence.** The correct value is `Π_a (Ea ⇒ P(a))`: every element has the
property to the extent that it exists. Badiou's counter-envelope `Π_a P(a)`
agrees with this when every constant exists absolutely, since `M ⇒ q = q`.
That is the situation of his examples on pp. 180–181: the hills, the noise
of the motorcycle and the ivy all appear in the autumn world with full
intensity. But Book III gives elements degrees of existence, and the
postulate of materialism puts an inexistent into every object. Read with
the elements of an object as the constants, the counter-envelope is then `µ`
for every property: by Badiou's own argument on p. 181, the inexistent is "a
single case [that] counts as an objection to the universal totalization",
whatever the property. Every universal statement about every object would be
absolutely false, including "everything exists".

If instead only the absolutely existing elements are named as constants,
the counter-envelope over them is an upper bound for the right value, not
the value. At each named constant `M ⇒ P(a) = P(a)`, but the partially
existing elements still pull `Π_a (Ea ⇒ P(a))` down.

The repair is small and standard. It is the universal quantifier of Scott's
logic of partial elements for `Ω`-sets, and it uses only Badiou's own
operations: dependence `⇒` (p. 177) and the counter-envelope `Π` (p. 180).
So the claim of p. 175, that the universal quantifier "can be deduced from
originary transcendental operations", survives. Only the formula of p. 181
needs the existence of each element written into it.

## 5. Implications

* **The inexistent is not a counterexample.** In the topos, the proper
  inexistent satisfies every universal statement vacuously: its term is
  `µ ⇒ µ = M`. What does not appear in a world cannot object to a universal
  judgment about that world. On the literal p. 181 reading, the inexistent
  would refute every universal judgment about its object. Nothing in
  Badiou's account gives it that role. In Book V it is the point where an
  event can change the logic of the object, whose consequence is "to make
  exist within it the proper inexistent of the object-site" (p. 377).
* **Properties are extensional.** That a property cannot separate `a` from
  `b` beyond the degree `Id(a, b)` is the formal content of the idea that
  identity in a world is identity of appearing. The topos makes it a theorem
  about all properties, and Section 3 shows it is also all that is required.
* **One pattern for all six.** All of first-order logic now has its value
  in the transcendental: the four connectives (Section 11.5) and the two
  quantifiers (this note). Three of the six are exactly Badiou's operations:
  "and", "or" and "there exists". The other three are his operations taken
  within existence. Implication and negation are cut to the region where the
  element exists (Section 11.5), and "for all" weighs each element by its
  existence, `Π_a (Ea ⇒ P(a))`. At absolutely existing elements the
  difference disappears, which is why the examples of Book II never show
  it. At the inexistent the difference is total: under the literal rules,
  "not `P(Ø_A)`" is absolutely true for every `P`, and `Ø_A` makes every
  "for all `x`, `P(x)`" absolutely false.

## 6. Suggested edits

1. Section 11.5 (or a new 11.6, "The quantifiers"): replace the closing
   paragraph "Only the quantifiers remain unformalized …" with the pp. 179
   and 181 quotes, the two adjoints, and the three results
   `existsGlobal_property`, `forallGlobal_property` and
   `iInf_property_eq_bot`, with the verdict of Section 4. That paragraph's
   remark that "'for all' is its dual" holds for the adjoints but not for
   Badiou's formula: the dual of the envelope is the counter-envelope, and
   the right value is not the counter-envelope.
2. Section 19.1, item 2: the quantifiers are done; drop "Still to formalize
   are the quantifiers as internal operations".
3. Wherever the paper sums up what checks out (the introduction's list of
   findings, Section 18): p. 179 (∃ as envelope) is **proved**; p. 181 (∀
   as counter-envelope) is **false for every object with an inexistent, true
   for absolutely existing constants, and repaired as
   `Π_a (Ea ⇒ P(a))`**.
4. Appendix A: add `WorldQuantifiers.lean` with `existsMap_le_iff`,
   `le_forallMap_iff`, `chiMap_exists`, `existsGlobal`, `forallGlobal`,
   `propertyEquiv`, `existsGlobal_property`, `forallGlobal_property`,
   `iInf_property_eq_bot` and `forallGlobal_existence`.
5. Findings: Finding 32 in `ROADMAP.md`.
