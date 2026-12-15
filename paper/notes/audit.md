*Folded into paper.md, Sections 1.4, 2.2, 9.3, 10, 11, 12, 13.3, 14.3 and 17.1 (2026-12-15).*

*Update folded in (2026-12-15): Finding 7 restored with the machine-checked world H (`Inaccessible.lean`), paper Sections 2.2, 9.3, 9.4, 17.1, 18.*

# Fidelity audit: do the Lean definitions say what Badiou says?

Note for the editor. Lean file: `LogicsOfWorlds/Audit.lean`. It compiles
with no `sorry`, and every theorem in it uses only the standard axioms.

Lean checks that conclusions follow from definitions. It cannot check that
the definitions are Badiou's. This audit reread every core definition
against the PDF, looked for readings Badiou would reject, formalized the
strongest alternative where one exists, and rechecked the findings. The
short version: **the definitions hold up, but four findings have to be
reclassified, one of them reversed.**

## 1. Definitions checked against the text

| Concept | Text | Lean | Verdict |
|---|---|---|---|
| Transcendental | II.3, pp. 153–171: minimum, `∩`, envelope of every subset, distributivity | `Order.Frame` | Faithful. Reverse and dependence are defined as Badiou's envelopes and proved equal to Mathlib's (`reverse_eq_compl`, `dependence_eq_himp`). |
| Function of appearing | Ax. Id.1–2, pp. 243–244 | `Appearing` | Faithful. No reflexivity, as Badiou insists. |
| Atom | Ax. α.1, α.2, pp. 248–249 | `Appearing.IsAtom` | Faithful, word for word. |
| Real atom | "there exists a single `a ∈ A` such that …", p. 250 | `IsReal` (some `a`), `StrictMaterialist` (exactly one) | Both readings are formalized. The text supports both, and p. 251 ("two individuals … can perfectly well prescribe the same atom") contradicts the literal one. See §3. |
| Object, postulate | p. 251 | `Materialist` | Faithful. |
| Compatibility, order `<` | pp. 255, 257 | `Compat`, `Le` | Faithful. |
| Relation | `Eρ(a) = Ea`, `ρ(a ⌠ p) = ρ(a) ⌠ p`, p. 337 | `Relation` | Faithful, given that `a ⌠ p` names an atom. The alternative, a chosen element, needs a choice function Badiou never gives. |
| Consequence, real affection | pp. 370, 392 | `conseq`, `ReallyAffects` | Faithful, word for word. |
| Fact, singularity, event | pp. 392–394 | `IsFact`, `IsSingularity`, `Change.IsEvent` | Faithful. The event uses two indexings, and Badiou himself says the one-indexing equation is "formally impossible" (p. 393). |
| Point | "a surjective ∩-Σ function of T on {0, 1}", p. 439 | `BookVI.Point` | Faithful. Equivalent to Mathlib's `FrameHom T Prop`. |
| Isolate, atonic, tensed | pp. 444, 446; dictionary p. 598 | `IsIsolate`, `IsEmpty (Point T)`, `IsTensed` | Faithful. The dictionary confirms the literal definition of tensed: "as many points as there are transcendental degrees". |
| Interior of a set of points | p. 442 | `Int` | Faithful. |
| Body, efficacious part, organ | pp. 484–490 | `body`, `efficacious`, `TreatsPoint` | Faithful. Book VII points are taken as monotone maps with `φ(M) = 1`, and Book VI points plug in (`BookVI/Bodies.lean`). |
| World (ontology) | dissemination, totalization, transitivity, pp. 332–333 | `IsClosedWorld` | Faithful to the closure conditions. **But "inaccessible" was mistranslated.** See §2.1. |

## 2. Findings that change

### 2.1 Finding 7 (inaccessibility) is reversed for its stated counterexample

The paper says "every world is measured by an inaccessible cardinal" is
false, because `V_(ω+ω)` is a closed world whose cardinality `ℶ_ω` is not
inaccessible. That used the *standard* notion: uncountable, regular and
strong limit. Badiou defines the word himself, in the dictionary (entry
"Cardinal, inaccessible", p. 581):

> "we will call 'inaccessible' those cardinals that cannot be obtained, on
> the basis of a smaller cardinal, by either of the two fundamental
> constructions of set theory: union … and the collection of parts"

He adds that `ℵ₀` "is nevertheless inaccessible". The standard notion
excludes `ℵ₀`, so this is clearly not the standard notion. It is an
infinite **strong limit** cardinal.

- `Audit.IsBadiouInaccessible κ := ℵ₀ ≤ κ ∧ IsStrongLimit κ`.
- `aleph0_badiouInaccessible`: `ℵ₀` qualifies, as Badiou says.
- `IsInaccessible.badiou`: every standard inaccessible qualifies.
- `omega_omega_badiouInaccessible`: **`V_(ω+ω)` qualifies.** So the
  counterexample in `Worlds.lean` refutes a claim Badiou did not make.
- `closedWorld_element_bounds`: what his proof on pp. 333–334 actually
  establishes holds in every closed world. No element, no power set of an
  element and no union of an element reaches the cardinality of the world.

**Is the dictionary claim then true? No, and this is now machine-checked**
(`LogicsOfWorlds/Inaccessible.lean`, `statement40_false`). Statement 40
says that every world's cardinality is inaccessible in Badiou's sense, i.e.
that no *smaller cardinal* reaches it. His proof only covers the
cardinalities of *elements* of the world. The gap is real.

- `H` is the set of all `z` of rank below `ω·3` all of whose iterated unions
  `⋃^k z` have fewer than `ℶ_ω` elements. It is transitive and closed under
  dissemination and totalization (`H_closed`), and every element of it has
  fewer than `ℶ_ω` elements.
- `|H| ≤ 2^ℶ_ω` (`card_H_le`), by induction on rank.
- `|H| > ℶ_ω` (`κ_lt_card_H`), by König's theorem. Choose a subset `u_n` of
  `V_(ω+n)` for every `n`, and bury `u_n` under `n` singletons. The set of
  the results lies in `H`, because its `k`-fold union only reaches the
  `u_n` with `n ≤ k`. There are `∏ₙ 2^ℶₙ > ℶ_ω` such sets.

So `ℶ_ω < |H| ≤ 2^ℶ_ω`. The smaller cardinal `ℶ_ω` reaches `|H|` by a
single totalization, and `|H|` is not inaccessible even in Badiou's weak
sense.

**Verdict on Finding 7.** The finding is **restored with a new witness**.
On Badiou's own definition, "every world is measured by an inaccessible
cardinal" is false. The witness is `H`, not `V_(ω+ω)`, which does satisfy
his definition. What his demonstration on pp. 333–334 proves is the
element-level statement (`closedWorld_element_bounds`). The step from "no
being in the world reaches its size" to "no smaller cardinal does" is
where it fails: a world can be strictly larger than all of its beings by
more than one power-set step.

### 2.2 Finding 11 (topos) concerns a reading the text does not state

Finding 11 says the claim on p. 295 is false because the category of
objects with Book IV relations has no initial object. But p. 295 does not
mention relations. It says:

> "considering the world as a whole, we have the category of all the
> sheaves that go from the transcendental T towards all the objects of type
> (A, Id) … This structure is called the 'Grothendieck topos'."

Badiou's category is a category of **sheaves**, and morphisms of sheaves are
natural transformations. On that wording, the claim is true once `F_A` is
replaced by the sheaf of atoms (Finding 2). `Repair.lean` and
`Completion.lean` together show that the sheaves of atoms of objects are,
up to isomorphism, all the sheaves on `T`, which form a Grothendieck topos.
Badiou's own note on p. 548 points the same way. It speaks of an
isomorphism between "the topos" of sets indexed with no regard for the
postulate and "the topos" of sets indexed with it, and that is exactly the
content of `Completion.lean`.

**Recommendation.** Reclassify Finding 11 from "false statement" to "true
on the text's own wording, after the repair of Finding 2". Keep the
no-initial-object result as a warning about the tempting reading (objects
with relations as morphisms), not as a refutation.

### 2.3 Finding 10 (P.8's "hidden premise") is not a hidden premise

P.8 is proved for "a relation between two objects" (p. 337), and an object
is *by definition* a pair satisfying the postulate (p. 251). So the
postulate is a stated hypothesis. Lean's `P8` needs `WA.Materialist` only
because `Relation` is defined for arbitrary `T`-sets. What remains true is
that the proof goes through the notation `a ⌠ p`, which names an atom and is
realized by an element only under the postulate.

**Recommendation.** Drop "hidden premise" and keep this as a remark about
the notation.

### 2.4 Finding 13 (a "fact" may have existence µ) is answered in the text

Badiou derives `EA = µ` from `EA ⇒ EØA = M` and then rejects it: "This means
that A inexists and that, contrary to the hypothesis (existence of a site),
there was no subversive appearance" (p. 393). So `EA ≠ µ` is part of what he
means by a site. His definition of fact omits the clause, but his argument
supplies it.

**Recommendation.** Reclassify from "definitional gap" to "omitted clause,
supplied by the argument". `fact_not_sublates` already carries the
hypothesis.

## 3. Findings that survive, with what they depend on

- **Findings 1, 2, 4, 6, 9, 15, 17, 18 (the amphiboly).** The text check
  confirms both sides of the inconsistency. p. 250 says "a single `a`", and
  p. 251 says two individuals "can perfectly well prescribe the same atom".
  These findings hold on the existence reading and vanish on the strict
  reading (`Strict.lean`). That is the honest status: they are findings
  about an inconsistency in the text, not about one definition.
- **Findings 17 and 18 in a real event** (`Audit.BodyEvent`). Book VII
  assumes the object "is a site, and more particularly an event" (p. 484).
  The original counterexample was a bare object. It now comes from a Book V
  event, `BodyEvent.isEvent`. Its before-state obeys even the **strict**
  postulate (`before_strict`), and `ε` is the former proper inexistent
  (`trace`). Formula 8 still fails (`formula8_false_after_event`): the
  element that is absolutely identical to `ε` is the site itself. So the
  counterexample needs non-strictness only *after* the event.
- **Finding 12** (no strong singularity in one indexing). Badiou says this
  himself ("the equation is also formally impossible", p. 393). It is a
  confirmation, not a finding against him.
- **Finding 20** (points do not conserve the reverse). It survives, but it is
  narrower than it looks. The only instance Badiou uses,
  `φ(¬µ) = ¬φ(µ)`, holds (`Point.map_compl_bot`), and so does one half of
  the general claim, `φ(¬p) = 1 ⇒ φ(p) = 0` (`Point.compl_imp_not`). Only
  the other half fails.
- **Finding 23** (tensed). It survives: the dictionary repeats the literal
  definition. On the charitable alternative ("every degree is separated by
  points", i.e. enough points), `P(E)` qualifies
  (`BookVI.powerset_enoughPoints`).
- **Findings 3, 5, 8, 14, 16, 19, 21, 22.** No reading-sensitivity found.
  Finding 3 rests on reading "constructed on the basis of the postulate"
  (p. 262) as a claim about logical dependence. It could also mean the
  notion of an atom prescribed by an element. This is harmless either way.

## 4. Do the counterexamples satisfy all of Badiou's axioms?

The axioms Id.1–2 are fields of `Appearing`, so every object in Lean
satisfies them by construction. The postulate is the one axiom that has to
be proved for each case, and it is proved for every counterexample that a
claim about objects needs:

| Counterexample | Used for | Postulate | Strict postulate |
|---|---|---|---|
| `Counterexample.W` (Fin 3 over Prop) | Findings 1, 17, 18 | `materialist` | fails, by design |
| `twoInexistents` | Finding 9 | `twoInexistents_spec` | fails, by design |
| `Swap` | Finding 16 | both indexings | both indexings |
| `NoDeath` | Finding 15 | both indexings | fails, by design |
| `PartialExample` | partial sublation | both indexings | n/a |
| `Audit.BodyEvent` | Findings 17, 18 in an event | both indexings | before-state |
| `Chain3`, `Tree.World` | Findings 20, 23; atonic | (transcendentals, not objects) | n/a |

The points used are genuine Book VI points (surjective ∩-Σ maps), not a
weakened notion. The two-element `Prop` is a legitimate transcendental:
it is the transcendental of ontology, `T0`.

## 5. A bonus: Badiou's note on the Kronecker object checks out

In the notes (pp. 546–547), Badiou reports an objection: the Kronecker
indexing of a pure set does not satisfy the postulate, because nothing
prescribes the null atom. He answers it with the "canonical classical
exposition" `A* = {∅} ∪ {{x} | x ∈ A}`.

- `Kronecker.kronecker_not_materialist`: the objection is right.
- `Kronecker.star_strict`: the reply is right, and on the strict reading
  too, with `∅` as the unique proper inexistent.

## 6. What this audit could not settle

- **Sets versus types.** Badiou's multiples are sets inside a world. Lean
  uses arbitrary types. No finding uses a type that could not be a set.
- **The site.** `A ∈ A` is modelled by a designated element (`BookV/Site.lean`
  explains why it must be). Badiou says the same (p. 391).
- **The transcendental is fixed across an event.** Badiou's formulas compare
  `EØA = µ` and `EØA = M` in one `T`, so this matches his usage, and
  `Recast.lean` treats the alternative.
- **Book I** was merged into main while this audit ran. It is covered in §8 below.

## 7. Suggested changes to the paper

1. Finding 7: rewrite as in §2.1. Badiou's own definition is the strong
   limit one, and `V_(ω+ω)` meets it. His proof establishes only the
   element-level bound. The claim still fails on his definition, with the
   machine-checked witness `H` (`Inaccessible.lean`).
2. Finding 11: reclassify as in §2.2. In §2.2 and §17.1 of the paper,
   "Morphisms of a world: Badiou's relations" should read "sheaf
   morphisms, per p. 295".
3. Finding 10: drop "hidden premise".
4. Finding 13: "omitted clause, supplied by the argument on p. 393".
5. Finding 12: "confirmed, acknowledged by Badiou".
6. Findings 17 and 18: mention that they arise in a genuine event whose
   before-state is strict.
7. Section 17.1: add rows for "inaccessible" and for the p. 295 category.

## 8. Addendum: Book I and the five conditions (`BookI/`)

These files were merged during the audit and were checked afterwards.

- **Mathemes** (`Matheme.lean`). The three subject-forms match Statement 9
  (p. 570) and the displays on pp. 53, 56 and 60 symbol for symbol:
  faithful `ε/¢ ⇒ π`, reactive `¬ε/(ε/¢ ⇒ π) ⇒ π̶`, obscure
  `(C ⇒ (¬ε ⇒ ¬¢))/π`. The five operations are those of Statement 7.
- **Five conditions** (`Conditions.lean`, p. 490). Conditions 1, 2, 4 and 5
  are read word for word. Condition 3 adds one clause, that the extra
  incorporated element *exist*. This is a judgment call, and the file flags
  it. Without the clause the condition is empty, because every inexistent
  is incorporated (`inexistent_mem_body`). So the added clause is the
  charitable reading, not a stronger one.
- **Organs in classical worlds** (`boolean_treatable_iff`). The striking
  result that classical worlds are almost always inorganic rests on the
  criterion "the envelope of the efficacious part differs from `ε`". That
  is Badiou's own criterion: on p. 491 he argues for the possibility of an
  organ precisely from the envelope's existence falling below `M`. The
  result therefore does not depend on a reading he would reject. It does
  depend on the strict postulate, which is the reading under which organs
  are well defined at all (Finding 18).
- **Living** (`Lives`, Conclusion, p. 508). The definition "an active
  element of the body of a treated point" paraphrases p. 508 closely. It is
  a reasonable formalization of a non-technical passage, and the notes
  should present it as such, not as Badiou's definition.
