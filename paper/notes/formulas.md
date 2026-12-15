*Folded into paper.md, Section 11.7 (as part of Finding 40), with edits to Section 19.1 and Appendix A (2026-12-15).*

# Note for the editor: formulas in a world (relations and nested quantifiers)

File: `LogicsOfWorlds/WorldFormulas.lean`, building on
`WorldQuantifiers.lean` (paper Section 11.6). It compiles with no `sorry`,
and every theorem below depends only on Lean's three standard axioms.

Suggested place in the paper: the end of Section 11.6, which says that the
quantifier theorems "cover the projections of products, from which nested
quantifiers over relations are built (pp. 181–182)". This note builds them,
for every first-order formula, and works out Badiou's own example. It also
gives a short, sharp comparison between the world's logic and Badiou's
clauses read literally (Section 4).

## 1. What Badiou says

After the two quantifiers, Badiou turns to relations: "It is possible to
give a value to this type of statement in a transcendental on the basis of
constants" (p. 181), using "the operations ∩ and Σ (for example) to give a
value to 'and' or to 'there exists'" (p. 181). The general presentation,
"employing relations with n terms" (p. 181), "is replete with
extraordinarily bothersome subtleties of notation, especially when it is a
question of dealing in detail with quantifiers" (p. 182). He then warns:

> "if you try to establish the protocol of evaluation for formulas of the
> type 'for all x's, there exists y such that for all z's we have
> ℜ(x, y, z)', that is (∀x)(∃y)(∀z) [ℜ(x, y, z)], you need to be very
> careful! … But it can be done." (p. 182)

His stated aim is "to bring formal logic back to its true essence: a
transcendental algebra" (p. 182).

Two remarks from Book II and Book III matter below: "existence is not a
category of being (of mathematics), it is a category of appearing (of
logic)" (p. 208), and the proper inexistent `Ø_A` is "in the world a being
whose being is attested, but whose existence is not" (p. 343).

## 2. What is proved

**Formulas.** `Formula Rel n` is the type of first-order formulas with `n`
free variables, built from relation symbols of any arity with "and", "or",
"implies", "not", "there exists" and "for all".

**Their meaning in the topos** (`sem`). A formula with `n` free variables
means a subobject of `A^n`, the product of `n` copies of the object
(`tupleSheaf`, proved to be the categorical product in
`tupleSheafIsLimit`). The meaning is built only from the topos: atomic
formulas by pullback, the connectives by the operations on subobjects
(Section 11.5), the quantifiers by image and universal quantification along
the projection `A^(n+1) → A^n` (Section 11.6). Nothing in this definition
mentions degrees.

**Forcing** (`force`, `chiMap_sem_val`). The truth value of a formula at a
tuple `v` of sections over a degree `p` is computed clause by clause:

| formula | value at `v` over `p` |
|---|---|
| `R(x_{t 0}, …)` | the value of `R` at the substituted tuple |
| `φ ∧ ψ`, `φ ∨ ψ` | `φ ∩ ψ`, `φ ∪ ψ` |
| `φ → ψ`, `¬φ` | `(φ ⇒ ψ) ∩ p`, `¬φ ∩ p` |
| `∃x φ` | `Σ` over `r ≤ p` and sections `a` over `r` of `φ(a, v restricted to r)` |
| `∀x φ` | `p ∩ Π` over `s ≤ p` and sections `a` over `s` of `s ⇒ φ(a, v restricted to s)` |

This is the Kripke–Joyal semantics of a topos of sheaves on a frame. Note
that each quantifier step evaluates the rest of the formula at the
*restriction* of the tuple to a smaller degree, Badiou's localization
`a ⌠ p` (p. 253).

**The protocol on elements** (`eval`, `force_eltTuple`). For an object
`(A, Id)` that obeys the postulate of materialism, the values at tuples of
elements `w` are computed by the following protocol, where
`E(w) = Π_i E(w_i)` is the existence of the tuple:

| formula | value at `w` |
|---|---|
| `ℜ(t(w))` | `ℜ(t(w)) ∩ E(w)` |
| `φ ∧ ψ`, `φ ∨ ψ` | `φ ∩ ψ`, `φ ∪ ψ` |
| `φ → ψ`, `¬φ` | `(φ ⇒ ψ) ∩ E(w)`, `¬φ ∩ E(w)` |
| `∃x φ` | `Σ_a φ(a, w)` |
| `∀x φ` | `E(w) ∩ Π_a (Ea ⇒ φ(a, w))` |

The truth value of a sentence is this protocol at the empty tuple, whose
existence is `M` (`sentence_val`).

**Badiou's example** (`eval_example`). In every object that obeys the
postulate,

> `(∀x)(∃y)(∀z) ℜ(x, y, z)` has the value
> `Π_a (Ea ⇒ Σ_b (Ea ∩ Eb ∩ Π_c (Ec ⇒ ℜ(a, b, c))))`.

**The clauses read literally** (`evalLiteral`): Badiou's operations with no
existence anywhere, so `∀` is the plain counter-envelope, `→` plain
dependence and `¬` the plain reverse. Interpret a one-place `R` as the
whole object, so that `R(a)` has the value `Ea` and says "`a` exists"
(`relVal_of_top`). Then, in every object that obeys the postulate:

| sentence | in the topos | read literally |
|---|---|---|
| "everything exists", `∀x R(x)` | `M` (`eval_everythingExists`) | `µ` (`evalLiteral_everythingExists`) |
| "something does not exist", `∃x ¬R(x)` | `µ` (`eval_somethingInexists`) | `M` (`evalLiteral_somethingInexists`) |

The literal reading gets both exactly backwards, and in both cases the
proper inexistent decides it: it is the counterexample to the first and the
witness of the second.

## 3. What checks out and what does not

**"It can be done" checks out**, and more than that: the protocol is not a
choice. The topos fixes the meaning of every formula, and that meaning is
computed by Badiou's own operations (`∩`, `∪`, `⇒`, `¬`, `Σ`, `Π`) on the
values of the relations at the elements. A world's first-order logic really
is "a transcendental algebra": nothing beyond `T` and the degrees of
existence of the elements enters.

**What "be very careful" turns out to mean.** The "bothersome subtleties
of notation" disappear once variables are de Bruijn indices (a formula with
`n + 1` free variables binds the newest one). The real subtlety is existence. The
protocol writes `E(w)` in at three places, implication, negation and "for
all", and every quantifier step re-evaluates the rest of the formula at a
localized tuple. Without the existence terms, the clauses give the wrong
values (Section 11.6 for one quantifier, the table above for sentences).

## 4. What it means

**The world's logic cannot say that there is an inexistent.** In every
world, "something does not exist" has the value `µ`: existential
quantification counts each element only to the degree that it exists, and
an element that does not exist counts for nothing. The inexistent is still
an element of the underlying multiple `A`. Its being is a fact about the
set, not something the world's logic can assert. This is Badiou's own
distinction: existence "is a category of appearing (of logic)" (p. 208),
and `Ø_A` is "a being whose being is attested, but whose existence is not"
(p. 343). The literal clauses would make the logic of the world assert,
with maximal truth, that something does not exist. That conflates being and
existence, which is exactly what Badiou says must not be done. On this
point the topos is more faithful to Badiou than his own clauses.

**Everything that appears, appears.** "Everything exists" is maximally true
in the world's logic, as it should be in a logic of appearing, where to be
counted is to exist to some degree.

## 5. Caveats

* The language is single-sorted: all variables range over one object.
  Relations between different objects work the same way but are not
  spelled out.
* Relation symbols are interpreted as subobjects of `A^m`, and Badiou's
  `ℜ(a, b, …)` is the value of that subobject at the tuple. For `m = 1`
  these are exactly the identity-respecting properties of Section 11.6
  (`propertyEquiv`); the analogue for `m > 1` is not spelled out.
* There is no equality symbol. That `x = y` has the value `Id(x, y)` is the
  standard Fourman–Scott fact and is not formalized here.

## 6. Suggested edits

1. Section 11.6: after "from which nested quantifiers over relations are
   built (pp. 181–182)", add the p. 182 quote, the two tables of Section 2,
   `eval_example`, and the comparison table, with the point of Section 4.
2. Appendix A: add `WorldFormulas.lean` with `tupleSheafIsLimit`, `sem`,
   `force`, `chiMap_sem_val`, `eval`, `force_eltTuple`, `sentence_val`,
   `eval_example`, `evalLiteral` and the four existence theorems.
3. Findings: Finding 40 in `ROADMAP.md`.
