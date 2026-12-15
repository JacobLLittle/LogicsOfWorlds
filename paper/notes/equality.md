*Folded into paper.md, Section 11.8 (Finding 48), with rows in Sections 2.1, 2.2, 19.1 and Appendix A (2026-12-15).*

# Note for the editor: equality in a world (`Id` is the truth value of `x = y`)

File: `LogicsOfWorlds/WorldEquality.lean`, building on `WorldFormulas.lean`
(paper Section 11.7). It compiles with no `sorry`, and every theorem below
depends only on Lean's three standard axioms.

It settles two of the three items left in Section 19.1, item 2: equality as
`Id`, and the order isomorphism between the subobjects of `1` and `T`. What
remains there is relations between different objects.

Suggested place in the paper: a new Section 11.8, "Equality", after the
formulas of Section 11.7.

## 1. What Badiou says

The function of appearing is "a function Id(x, y)—to be read as 'degree of
identity of x and y'—which to every pair {x, y} of elements of A makes
correspond an element p of T" (p. 243). If `Id(x, y) = M` the two are
"absolutely identical"; if it is `µ` they are "absolutely non-identical, or
absolutely different" (p. 244).

He refuses reflexivity on purpose. "The axiom of rigid (or reflexive)
identity would be written as follows: Id (x, x) = M", and this "is certainly
true if one wishes to speak of the identity 'in itself' of the pure multiple
x. But we are concerned with the appearing of x in the world m" (pp.
244–245).
Self-identity becomes existence: "existence is the degree according to which
it is identical to itself to the extent that it appears in the world"
(p. 246; also p. 208).

Of an inexistent (`Ex = µ`) he writes: "from the point of view of appearing
x is absolutely non-identical to itself", and then corrects himself in the
same sentence: what inexists "is not identical in it to anything (or rather,
it does not let any identity to another appear)" (p. 247).

Components must respect identity: "Ax. α.1: α(x) ∩ Id(x, y) ≤ α(y)" (p. 248).
And the equality he works with is not identity in being: "The equality a = b
that we're dealing with is not the ontological identity of the elements a
and b considered in their pure multiple-being. It is the identity in
appearing, or the purely logical identity, of the atoms a(x) and b(x)
prescribed by the elements a and b" (p. 259).

## 2. What is proved

**Equality in the topos.** A topos has its own equality: the diagonal
`G ⟶ G × G`, `x ↦ (x, x)`, as a subobject of `G × G` (`eqSubobject`). A
pair of sections over `p` is equal exactly as far as the two sections agree:
`x = y` holds after restriction to `r` iff `x` and `y` restrict to the same
section over `r` (`le_chiMap_eq_iff`).

**The main theorem** (`chiMap_eq_eltTuple`). For any two elements `a, b` of
any `T`-set,

> the truth value of `a = b` in the topos of the world is `Id(a, b)`.

No postulate is needed. So a relation symbol interpreted as equality takes
the value `Id` in the formulas of Section 11.7 (`relVal_of_eq`).

**Consequences.**

| statement | value | Lean |
|---|---|---|
| `a = a` | `Ea` | `eval_selfEq` |
| `∃y (y = a)` | `Ea` | `eval_existsEq` |
| `a = b` takes its largest value `Ea ∩ Eb` | iff `a ‡ b` (p. 255) | `compat_iff_chiMap_eq` |
| `a = b` has the value `Ea` and the value `Eb` | iff `a`, `b` prescribe the same atom (P.2, p. 252) | `atomOf_eq_iff_chiMap_eq` |
| any formula `φ`: `φ(w) ∩ Id(w, w') = φ(w') ∩ Id(w, w')` | Leibniz's law, graded | `eval_inf_IdTuple` |
| any `φ(x)`: `φ(x) ∩ Id(x, y) ≤ φ(y)` | Ax. α.1 (p. 248) | `eval_isComponent` |
| `Id(w, w') = M` | `φ(w) = φ(w')` for every `φ` | `eval_eq_of_IdTuple_eq_top` |

Here `Id(w, w') = Π_i Id(w_i, w'_i)` for tuples. The last three use the
postulate of materialism (through `force_eltTuple`); the first four do not.

**The law of identity, and Badiou's clauses read literally.**

| sentence | in the topos | read literally |
|---|---|---|
| `∀x (x = x)` | `M` (`eval_lawOfIdentity`) | `µ` (`evalLiteral_lawOfIdentity`) |
| `∃x ¬(x = x)` | `µ` (`eval_someNonSelfIdentical`) | `M` (`evalLiteral_someNonSelfIdentical`) |

The literal values hold in every object under the postulate, because every
object has an inexistent (p. 323).

**Global truth values as an order** (`subobjectTerminalOrderIso`). The
bijection between the subobjects of `1` and the degrees of `T` from Section
11.5 is an order isomorphism: one global truth value entails another exactly
when its degree is smaller.

## 3. What checks out and what does not

**`Id` is the degree of identity, in the strongest sense.** It is the truth
value of `a = b` in the world's own logic. Badiou's contrast on p. 259
between "the ontological identity of the elements" and "the purely logical
identity" is exactly the contrast between equality of elements of the set
`A` and the topos's equality. Two elements that are distinct in being can
be equal in the world's logic with the value `M`.

**Existence as self-identity checks out** (pp. 208, 246): `a = a` has the
value `Ea`. Existence is not even a primitive of the world's logic: it is
definable, as `∃y (y = a)`.

**Refusing reflexivity is consistent with a law of identity** (p. 244).
`Id(a, a) = M` fails for elements that do not exist absolutely, as Badiou
wants, but the law `∀x (x = x)` still has the value `M`, because the world's
"for all" counts each element only as far as it exists (Section 11.6). The
law holds for what appears, and each instance `a = a` holds exactly as far
as `a` appears.

**Ax. α.1 extends to every formula.** Badiou imposes `α(x) ∩ Id(x, y) ≤ α(y)`
on components by hand (p. 248). In the topos it is a theorem for every
formula, of any number of variables: whatever the world's logic can say
about `w`, it says about `w'` as far as the two are identical. So every
formula with one free variable defines a phenomenal component, and elements
that are absolutely identical in the world cannot be told apart by anything
the world's logic can express. This is the "indiscernible ... from the
standpoint of appearing" of p. 224, for the whole logic.

**Compatibility and P.2 get logical readings.** `a ‡ b` says that `a = b`
is true wherever both exist; the atoms of `a` and `b` are equal (P.2) iff
`a = b` is true wherever either exists.

**The gloss on p. 247 does not check out as written.** If "absolutely
non-identical to itself" means that `¬(x = x)` has the value `M`, as it does
under Badiou's clause for negation (the reverse of `µ` is `M`), then every
world would make "something is not identical to itself" absolutely true and
the law of identity absolutely false: that is the literal column of the
table above. In the topos both come out the other way. At an inexistent `z`,
both `z = z` and `¬(z = z)` have the value `µ` (negation is cut to existence,
Section 11.5). Badiou's self-correction in the same sentence, "(or rather, it
does not let any identity to another appear)", is exactly what the topos
says: nothing about the inexistent appears, neither its identity nor its
non-identity.

## 4. What it means

The logic of a world is a logic with graded equality, of the kind studied by
Fourman and Scott and in Scott's logic of existence: equality is a truth
value, `a = a` measures existence, and the laws of equality (symmetry,
transitivity, substitution of equals) hold without reflexivity. Badiou's two
axioms for `Id` (p. 244) are exactly the laws of such an equality, and his
definition of existence is its existence predicate.

The sharpest consequence is the separation of being and appearing that
Badiou insists on. Identity in being is extensional: two multiples with one
different element are absolutely different (p. 155). The world's logic does
not see that identity at all. It sees only `Id`, and what has `Id = M` is,
for that logic, one and the same.

## 5. Caveats

* Equality enters the formula language as a relation symbol interpreted by
  the diagonal, not as a new constructor; the results hold for every symbol
  so interpreted.
* The value of `a = b` and the facts about compatibility and P.2 hold for
  every `T`-set. Leibniz's law and indiscernibility are stated for the
  protocol values and use the postulate to identify them with the topos
  values.
* Relations between different objects are still not spelled out (Section
  19.1).

## 6. Suggested edits

1. New Section 11.8, "Equality": the main theorem with the quotes from
   pp. 243 and 259, the two tables, and the readings of pp. 244–248.
2. Section 19.1, item 2: equality as `Id` and the order isomorphism are
   done; relations between different objects remain.
3. Appendix A: add `WorldEquality.lean` with `eqSubobject`,
   `le_chiMap_eq_iff`, `chiMap_eq_eltTuple`, `relVal_of_eq`, `eval_selfEq`,
   `eval_existsEq`, `compat_iff_chiMap_eq`, `atomOf_eq_iff_chiMap_eq`,
   `eval_inf_IdTuple`, `eval_isComponent`, `eval_eq_of_IdTuple_eq_top`, the
   four law-of-identity theorems, and `subobjectTerminalOrderIso`.
4. Findings: Finding 41 in `ROADMAP.md`.
