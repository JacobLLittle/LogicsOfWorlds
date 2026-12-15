*Folded into paper.md, Section 11.9 (Finding 49), with a pointer from Section 10.6 and rows in Sections 2.1, 2.2, 19.1 and Appendix A (2026-12-15).*

# Note for the editor: relations between different objects

Files: `LogicsOfWorlds/WorldSorts.lean` (formulas over several objects) and
`LogicsOfWorlds/WorldRelations.lean` (Badiou's relations are the functional
relations of the world's logic). Both compile with no `sorry`, and every
theorem below depends only on Lean's three standard axioms
(`fullPoint_not_materialist` on none).

This settles the last item of Section 19.1, item 2 ("What remains is
relations between different objects"), and the "m-ary analogue" of the
properties of Section 11.6 that was left open in the topos line.

Suggested place in the paper: a new Section 11.9, "Relations between
objects", after 11.8, with a pointer from Section 10.6.

## 1. What Badiou says

Relations come after objects and are ruled by them. In the conceptual
exposition: "a relation is a connection between objective multiplicities—a
function—that creates nothing in the register of intensities of existence,
or in that of atomic localizations, which is not already prescribed by the
regime of appearance of these multiplicities" (p. 301); "a relation creates
nothing, neither in the order of existence, nor in that of localization"
(p. 327).

In the formal exposition he starts from this conservation: "a functional
connection between objects is identifiable as a relation only to the extent
that it 'conserves' the principal transcendental particularities of these
objects, in particular the degrees of existence and the localizations ...
There is a resistance of matter" (p. 336). For the connection itself, "it is
simplest to use the old concept of function" (p. 337), and the definition
is:

> "A 'relation' from an object (A, α) to an object (B, β) is a function ρ of
> set A towards set B which satisfies, for every a ∈ A: Eρ(a) = Ea,
> ρ(a ⌠ p) = ρ(a) ⌠ p" (p. 337)

His summary of a world lists it as item 5: "Between two objects (A, α) and
(B, β), there can exist relations, that is functions of A towards B that
conserve the essential givens of appearing: intensities of existence and
localizations" (p. 339). And one consequence: "every relation conserves
inexistence" (p. 342).

So a relation is defined in two registers at once. The function `ρ` is a
map between the underlying sets, an object of ontology. The two conditions
are measured in the transcendental, the register of appearing. The question
this note answers is whether the world's own logic can see relations: is a
relation something a world can state about two of its objects, in its own
language and with its own degrees of truth?

Topos theory has a ready-made candidate. In a topos, a map from `A` to `B`
is the same thing as a *functional relation*: a subobject `R` of `A × B`
such that the internal logic validates "every `x` has an image",
`(∀x : A)(∃y : B) R(x, y)`, and "the image is unique",
`(∀x)(∀y)(∀y') (R(x, y) ∧ R(x, y') ⇒ y = y')`. For `T`-sets this is how
Fourman and Scott define the maps in the first place. Stating these two
sentences needs variables ranging over two different objects, which the
formulas of Section 11.7 did not have.

## 2. What is proved

### 2.1 Formulas over several objects (`WorldSorts.lean`)

A world has many objects, so its logic is many-sorted: each variable has a
sort, and each sort names an object.

* **Products of different objects.** For a list of sorts `Γ`, the product
  `Π_i A_(Γ i)` of the objects it names is built as a sheaf of tuples of
  sections and proved to be the categorical product in Mathlib's category of
  sheaves (`ctxSheaf`, `ctxSheafIsLimit`).
* **Formulas.** `Formula Rel Γ` has free variables of sorts `Γ`; every
  quantifier binds a variable of a stated sort. An atomic formula applies a
  relation symbol, whose argument sorts are fixed, to any variables of the
  right sorts; a proof term checks the sorts, so one symbol can be used at
  several places of a formula, as in `R(x, y) ∧ R(x, y')`.
* **Meaning in the topos.** `sem` sends a formula to a subobject of the
  product of its sorts, using only the topos: pullback, the lattice and
  Heyting operations on subobjects, and image and universal quantification
  along projections.
* **Forcing and the protocol.** Its truth value is Kripke–Joyal forcing
  (`chiMap_sem_val`), and when every object obeys the postulate it is
  Badiou's protocol with existence written in, each quantifier ranging over
  the elements of its own object (`force_eltTuple`, `sentence_val`). This is
  the many-sorted version of Section 11.7.
* **Totality.** "Every `x` in `A` is related to some `y` in `B`" has the
  value `Π_a (Ea ⇒ Σ_b R(a, b))` (`eval_totality`).

### 2.2 Predicates on a product (`WorldRelations.lean`)

Call a subobject of `A × B`, or of any product of objects, a predicate.

* **Every predicate respects identity**, in every argument:
  `R(w) ∩ Id(w, w') = R(w') ∩ Id(w, w')` for tuples `w, w'`
  (`tupleVal_inf_IdTuple`; for pairs `relVal_inf_Id_left`,
  `relVal_inf_Id_right`). No postulate is needed.
* **Predicates are degree assignments** (`predicateEquiv`,
  `subobjectPredicateEquiv`). When the objects obey the postulate, the
  subobjects of `Π_i A_i` correspond one to one with the assignments of a
  degree `P(w)` to each tuple of elements such that `P(w) ≤ E(w)` (the
  existence of the tuple) and `P(w) ∩ Id(w, w') ≤ P(w')`. For one object
  this is the description of properties in Section 11.6
  (`Appearing.propertyEquiv`); here it holds for any number of variables
  over any objects.
* **Equality on `B`** is the diagonal `B ⟶ B × B` (`eqSorted`), and the
  degree of `b = b'` is `β(b, b')` (`chiMap_eqSorted_pair`), with no
  postulate, as in Section 11.8.

### 2.3 Every relation is total and functional

The graph of a relation `ρ` gives the pair `(a, b)` the degree
`β(ρ(a), b)`: how far `b` is identical to the image of `a`.

* **The graph is a predicate** (`graphSubobject`,
  `graphSubobject_eltTuple`): it is bounded by existence because
  `Eρ(a) = Ea`, and it respects identity because of P.8, "a relation does
  not create difference" (p. 337). P.8 uses the postulate on `A` (Section
  10.4).
* **The graph is total** (`graph_total`): "every `x` has an image" has the
  value `M`. The witness for `a` is `ρ(a)` itself, related to `a` to the
  degree `Eρ(a) = Ea`.
* **The graph is functional** (`graph_functional`): "the image is unique"
  has the value `M`, by the symmetry and transitivity of `β` alone.

### 2.4 Every total functional predicate is a relation

**Theorem** (`exists_relation_of_functional`). Let `B` obey the postulate of
materialism. If a predicate `R ⊆ A × B` is total and functional, both with
the value `M`, then there is a relation `ρ` from `A` to `B` (in the sense of
p. 337) with `R(a, b) = β(ρ(a), b)` for all `a, b`. No postulate is needed
on `A`.

The proof shows how Badiou's two conditions arise from the logic.

1. Fix `a`. The degrees `b ↦ R(a, b)` form a component of `B`. It satisfies
   Ax. α.1 because every predicate respects identity, and Ax. α.2,
   `R(a, b) ∩ R(a, b') ≤ β(b, b')`, is exactly functionality. So it is an
   atom of `B`.
2. The postulate makes this atom real: there is an element, call it
   `ρ(a)`, with `β(ρ(a), b) = R(a, b)` for all `b`. This is the only place
   the postulate is used, and the only place a function on elements
   appears.
3. `Eρ(a)` is the extent of the atom, `Σ_b R(a, b)`. Totality gives
   `Ea ≤ Σ_b R(a, b)`, and every predicate is bounded by existence, so
   `Eρ(a) = Ea`.
4. Conservation of localization, `ρ(a ⌠ p) = ρ(a) ⌠ p`, follows because `R`
   respects identity in its first argument. Nothing more is needed.

### 2.5 The correspondence

* **`functional_iff_graph`.** When `A` and `B` obey the postulate, a
  subobject `X` of `A × B` is the graph of a relation iff "`X` is total" and
  "`X` is functional" both have the value `M`, with `=` the diagonal.
* **`graphSubobject_eq_iff`.** Two relations have the same graph iff they
  agree up to atoms: `ρ(a)` and `ρ'(a)` prescribe the same atom for every
  `a` (`Relation.Equiv`, `Repair.lean`).

Together: **relations taken up to atoms correspond one to one with the total
functional predicates on `A × B`.**

* **In the topos** (`functional_iff_graph_sem`, `sem_eq_top_iff`). When
  every object of the world obeys the postulate, the same holds with "has
  the value `M`" replaced by "is valid in the topos": the subobject that a
  sentence defines is the whole terminal object exactly when the protocol
  gives it the value `M`.

### 2.6 Values

| statement | value | Lean |
|---|---|---|
| `(∀x : A)(∃y : B) R(x, y)` | `Π_a (Ea ⇒ Σ_b R(a, b))` | `eval_totality` |
| `(∀x)(∀y)(∀y') (R(x, y) ∧ R(x, y') ⇒ y = y')` | `Π_{a,b,b'} (R(a, b) ∩ R(a, b') ⇒ β(b, b'))` | `eval_functionality` |
| `b = b'` (the diagonal) | `β(b, b')` | `chiMap_eqSorted_pair` |
| `(a, b)` in the graph of `ρ` | `β(ρ(a), b)` | `graphSubobject_eltTuple` |
| totality read with the literal `∀` of p. 181 | `µ`, for every predicate | `literal_totality` |

### 2.7 The postulate on `B` cannot be dropped

**Counterexample** (`materialism_needed`). Let `A` be the one-point object
whose element inexists (`point`, Section 10.2's `Strict.lean`), and `B` the
one-point object whose element exists absolutely, `β(*, *) = M`
(`fullPoint`). `B` is a `T`-set but not an object: its atom with constant
value `µ` is not real (`fullPoint_not_materialist`). Every predicate on
`A × B` is total and functional with the value `M`, because the only `a`
has `Ea = µ` and nothing is asked of it. But there is no relation from `A`
to `B` at all: `Eρ(a) = Ea` would force `M = µ`.

## 3. What checks out and what does not

**Badiou's definition is the right one.** For objects that obey the
postulate, his relations are exactly the maps that the world's logic itself
recognizes: the predicates that it counts, with the value `M`, as assigning
to each element of `A` exactly one element of `B`. This is a second,
independent confirmation of the repaired topos claim. `Repair.lean` showed
that relations up to atoms are the morphisms of the sheaves of atoms (Section
8, Section 11.3); here they are the functional relations of the internal
logic, which is the other standard description of the morphisms of a topos.
The two routes agree.

**The two conditions get a logical meaning.** Conservation of existence,
`Eρ(a) = Ea`, is totality: the world's "every `x` has an image" counts each
`x` as far as it exists (Section 11.6), and the image must exist exactly as
much. Conservation of localization, `ρ(a ⌠ p) = ρ(a) ⌠ p`, is not a separate
requirement on the logical side at all: it is automatic for anything the
world can state, because every predicate respects identity (Section 11.8).
What Badiou's word "function" contributes is uniqueness, and uniqueness is
Ax. α.2 for the degrees `R(a, -)`.

**"The old concept of function" is more than the world can see.** Badiou
takes `ρ` to be a set-theoretic function on the underlying multiples. The
world sees it only up to atoms: two functions that send each `a` to elements
prescribing the same atom have the same graph and are the same relation for
the world's logic. This matches the quotient that was needed to repair the
topos claim (Section 8). Badiou's own phrase, a connection that "creates
nothing" in existence or localization (p. 301), says that the relation is
fixed by what appears; the theorem says it is fixed by its graph, a purely
logical datum.

**The "resistance of matter" is the postulate on `B`** (p. 336). Going back
from the logical datum to a function on elements is exactly one use of the
postulate: each atom `R(a, -)` of `B` must be prescribed by an element. The
counterexample of Section 2.7 shows that without it the world's logic has
functional predicates that no function carries. It is also an instance of
p. 342: "every relation conserves inexistence". A relation must send the
inexistent element of `A` to an inexistent element of `B`, and a `T`-set
with no inexistent cannot receive it. The world's logic asks nothing of the
inexistent; the function must still put it somewhere.

**Read literally, Badiou's quantifier clause cannot express totality.** With
the counter-envelope `Π_a` for "for all" (p. 181, Section 11.6), "every `x`
has an image" would have the value `Π_a Σ_b R(a, b)`, and this is `µ` for
every predicate on every object that obeys the postulate, because the
inexistent of `A` is related to nothing to a positive degree
(`literal_totality`). The graph of the identity relation would not be total.
With existence written in, as the topos requires, it is `M` for every
relation.

## 4. What it means

Badiou subordinates relations to objects, following Leibniz: "neither
substance nor accident can enter a monad from without" (p. 327, his
quotation). The theorem gives this subordination a precise logical form. A
relation adds nothing to the two objects it connects: it is a two-place
predicate over them, of the kind the world's logic can already form, which
that logic judges to be total and single-valued. Everything about a
relation that matters in the world is in its graph, and the graph is a truth
value for each pair.

The dependence runs one way only, and the postulate of materialism marks the
direction. From relations to predicates needs only P.8, a consequence of
Badiou's two conditions. From predicates to relations needs the postulate on
the target, because a predicate gives, for each `a`, an atom of `B`, a way of
appearing, and only the postulate guarantees that every way of appearing is
the appearing of some element. In this sense the postulate is what lets the
logic of a world be carried by its multiples: it guarantees that every map
the world's logic can describe is realized by a function on elements.

The logic also suggests a notion Badiou does not use. Functionality has a
degree, `Π_{a,b,b'} (R(a, b) ∩ R(a, b') ⇒ β(b, b'))`, and so has totality. A
predicate can be a function only up to some degree, or total only on some
region of the transcendental. We have not developed this, but it would give
graded or partial relations between objects in a world.

## 5. Caveats

* Equality enters the formulas as a relation symbol interpreted by the
  diagonal. The theorems are stated for any interpretation of `=` with the
  degree `β`, and `chiMap_eqSorted_pair` shows that the diagonal is one.
* The values in Section 2.6 are protocol values. They are the topos values
  when every object obeys the postulate (`force_eltTuple`); the topos form
  of the correspondence is `functional_iff_graph_sem`.
* We do not formalize the general theorem that in every topos the maps are
  the functional relations; we prove the correspondence directly for
  Badiou's objects.
* `literal_totality` is a fact about the degrees; the many-sorted file does
  not define a literal protocol for whole formulas.

## 6. Suggested edits

1. New Section 11.9, "Relations between objects": the definition from
   p. 337 and the quotes from pp. 301, 336 and 342; the theorem of Section
   2.4 with its four-step proof; the correspondence of Section 2.5; the
   table; the counterexample; the readings of Section 3.
2. Section 10.6: one sentence pointing to 11.9 (relations are the
   functional relations of the world's logic).
3. Section 19.1, item 2: the internal logic is complete, including formulas
   over several objects and relations between objects.
4. Appendix A: add `WorldSorts.lean` (`ctxSheaf`, `ctxSheafIsLimit`,
   `Formula`, `sem`, `chiMap_sem_val`, `force_eltTuple`, `sentence_val`,
   `totality`, `eval_totality`) and `WorldRelations.lean`
   (`tupleVal_inf_IdTuple`, `predicateEquiv`, `subobjectPredicateEquiv`,
   `eqSorted`, `chiMap_eqSorted_pair`, `graphSubobject`,
   `graphSubobject_eltTuple`, `functionality`, `eval_functionality`,
   `graph_total`, `graph_functional`, `exists_relation_of_functional`,
   `functional_iff_graph`, `graphSubobject_eq_iff`, `sem_eq_top_iff`,
   `functional_iff_graph_sem`, `materialism_needed`,
   `fullPoint_not_materialist`, `literal_totality`).
5. Findings: Finding 42 in `ROADMAP.md`.
