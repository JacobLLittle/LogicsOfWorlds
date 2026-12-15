# Checking the Greater Logic: a machine-verified reading of Badiou's *Logics of Worlds*

*Working draft. This document grows with the formalization. Page numbers refer
to Alain Badiou, *Logics of Worlds: Being and Event II*, trans. Alberto
Toscano (London: Continuum, 2009). Lean names refer to files in this
repository.*

---

## 1. Introduction

*Logics of Worlds* (2006) is the sequel to *Being and Event* (1988). Where the
first book identified ontology, the science of being *as such*, with set
theory, the second asks how beings *appear* in a particular situation, which
Badiou calls a *world*. His answer is a "Greater Logic" (Books II–IV): a
mathematical theory of appearing built on complete Heyting algebras and,
ultimately, on sheaves and Grothendieck topoi.

Badiou does not just borrow these tools as metaphors. He states definitions
and axioms, and he writes out step-by-step proofs. That makes the Greater
Logic something we can check. This project translates his definitions into
the Lean 4 proof assistant, using the Mathlib library, and asks of each proof
whether it actually goes through.

Two rules govern the translation.

1. **Follow Badiou, not a textbook.** Where his definitions differ from the
   standard ones, we formalize his. Otherwise we could not tell whether a gap
   is his or ours.
2. **Mark every judgment call.** Where his text admits more than one reading,
   the Lean source says so in a comment marked **NOTE**, and this paper
   explains the choice.

A Lean file that compiles with no `sorry` is a complete, machine-checked
proof. Every result reported below compiles that way. The command
`#print axioms` confirms that the proofs use only Lean's standard axioms.

### Summary of findings so far

| # | Finding | Where | Severity |
|---|---------|-------|----------|
| 1 | The "complete form of the onto-logy of worlds" claims a *unique* gluing element. It is unique only up to prescribing the same atom. A three-element counterexample is machine-checked. | p. 294 | Real error in the statement; the proof is fine once restated |
| 2 | The transcendental functor is not a presheaf on elements, because restriction is not a function. It becomes one only after quotienting by "same atom". Badiou never does this, yet he calls `F_A` a sheaf. | pp. 290, 295 | Gap in the passage to "sheaf" |
| 3 | P.6 does not need the postulate of materialism, although Badiou says it does. | p. 262 | Overstatement |
| 4 | The definition of "real atom" asks for a *single* element, which contradicts P.2. | pp. 250–252 | Inconsistent wording |
| 5 | Lemma Ψ cites P.5 for a step that needs P.6. | p. 264 | Typo-level |
| 6 | The onto-logical order `<` is only a preorder on elements. Badiou flags this himself. | pp. 258–259 | Acknowledged by Badiou |
| 7 | "Every world is measured by an inaccessible cardinal" is false under Badiou's own closure conditions. `V_(ω+ω)` is a counterexample. | pp. 333–335 | Real error in a stated theorem |
| 8 | The sheaf structure Badiou attributes to objects exists for *every* `T`-set and needs no materialism. The postulate's real content is that every section comes from an element. | pp. 289–295 | Reframes the role of the postulate |
| 9 | "The" proper inexistent is not unique, and Lemma 4 of the Book IV appendix infers uniqueness from "appear identical". Same element/atom conflation as Finding 1. | pp. 342, 349 | Recurring pattern |
| 10 | P.8 ("a relation does not create difference") silently uses the postulate of materialism for the source object. | p. 338 | Hidden premise, within his assumptions |
| 11 | "A world … is a Grothendieck topos" fails for his category of objects and relations: it has no initial object, in any world. | p. 295 | Real error in the book's culminating claim, as stated |

Findings 1, 4, 6, 9 and 11 share one root. Badiou repeatedly treats two
elements that prescribe the same atom as if they were the same element. He
names this danger himself (the "ontological amphiboly", p. 258), but he does
not carry the warning through the scholium or Book IV. Lean refuses to make
that identification silently, so each instance shows up as either a false
uniqueness claim or a function that is not well defined.

The rest of the paper goes through the text in order.

---

## 2. The transcendental (Book II, Section 3)

**What Badiou means.** Every world has a scale on which things appear more or
less. Two things in a world can be more or less identical, and a thing can
exist more or less intensely. Badiou calls this scale the transcendental of
the world: "it is this scale that we call the transcendental" (p. 156).

He then lists its structure in four steps:

- an order `≤`, which need not be total, so two degrees can be incomparable
  (§3, pp. 157–159);
- a minimum `µ`, the degree of non-appearing (§4, pp. 159–160);
- a conjunction `p ∩ q`, the greatest degree below both `p` and `q` (§5,
  pp. 160–163);
- an envelope `ΣB` for *every* subset `B`, its least upper bound (§6,
  pp. 163–165), with conjunction distributing over envelopes:
  `p ∩ ΣB = Σ{p ∩ b | b ∈ B}` (§7, pp. 165–166).

**Formalization.** These conditions say exactly that `T` is a *frame*, also
called a complete Heyting algebra. Mathlib already has this as
`Order.Frame`, so the whole of Book II §3 becomes one typeclass assumption,
`[Order.Frame T]`. The file `Transcendental.lean` checks the small
propositions Badiou proves along the way, such as P.0 (`p ≤ q ↔ p ∩ q = p`,
p. 162) and the uniqueness of the minimum (p. 160), as a test that the
translation is faithful.

**Reverse and dependence (§§9–11, pp. 167–172).** Badiou defines the
*reverse* of a degree as an envelope, `¬p = Σ{q | p ∩ q = µ}` (p. 167), and
the *dependence* of `q` on `p` as `p ⇒ q = Σ{t | p ∩ t ≤ q}` (p. 171). These
are the Heyting negation and implication. We take his envelope definitions
literally (`reverse`, `dependence`) and prove they coincide with Mathlib's
`pᶜ` and `p ⇨ q`. His properties `p ∩ ¬p = µ`, `p ≤ ¬¬p`, `¬¬µ = µ`,
`¬¬M = M` and `p ⇒ q = M ↔ p ≤ q` all follow.

**Classical worlds (§5 and appendix, pp. 183–190).** Badiou calls a world
classical when its transcendental satisfies the following three properties,
which he proves equivalent:

> –the 'law' of double negation, or ¬¬p = p;
> –the 'principle' of the excluded middle, or p ∪¬p = M;
> –the equation ¬p = µ has only one solution, which is M. (p. 187)

`classical_tfae` proves the equivalence, following his cycle 1 → 2 → 3 → 1.
One precision: the equivalence holds only for the properties stated for
*all* degrees at once. Step 3 of his proof applies the third property to the
degree `p ∪ ¬p`, not to `p`. For a single degree, double negation does not
imply excluded middle (a regular open set in a topological space is a
counterexample). Badiou states the properties globally, so this is a
clarification, not an error.

**Assessment.** No issues. This part is standard lattice and Heyting-algebra
theory, presented correctly.

---

## 3. Objects and atoms (Book III, Section 3, §§1–6)

### 3.1 The function of appearing and existence

**What Badiou means.** A set `A` appears in a world when each pair of its
elements gets a degree of identity `Id(x, y)` in `T`. He requires two axioms
(p. 244):

> Ax. Id.1: Id(x, y) = Id(y, x)
> Ax. Id.2: Id(x, y) ∩ Id(y, z) ≤ Id(x, z)

He deliberately omits reflexivity, because "we do not want a rigid concept of
identity" (p. 244). The degree to which `x` is identical to *itself* then
becomes a variable quantity, its existence:

> "We will call degree of existence of x in the set A, and thus in the world
> m, the value taken by the function Id(x, x) in the transcendental of this
> world." (p. 246)

**Formalization.** The structure `Appearing T A` in `Object.lean` has a
field `Id : A → A → T` and the two axioms. Existence is
`E x := Id x x`. Mathematicians call such a structure a `T`-valued set or
Ω-set (Fourman–Scott, Higgs), though Badiou does not use these names.

**P.1** (p. 247), `Id(x, y) ≤ Ex ∩ Ey` ("one cannot be 'more identical' to
another than one is to oneself"), is proved as `Appearing.P1`, following
Badiou's own four-line derivation.

### 3.2 Atoms

**What Badiou means.** A *phenomenal component* of `A` is a function
`α : A → T`, read as the degree to which each element belongs to some part of
the appearing. An *atom* is a component that has, in appearing, at most one
element. He imposes (pp. 248–249):

> Ax. α.1: α(x) ∩ Id(x, y) ≤ α(y)
> Ax. α.2: α(x) ∩ α(y) ≤ Id(x, y)

The first says that what is very identical to a member is itself a member.
The second says that two members must be identical, so the component is
"simple, or marked by the One".

**Formalization.** `Appearing.IsAtom`. Badiou shows that each element `a`
prescribes an atom `a(x) := Id(a, x)` (p. 250). This is
`Appearing.atomOf_isAtom`.

### 3.3 Real atoms and the postulate of materialism

**What Badiou means.** An atom is *real* if it comes from an actual element.
His definition reads:

> "If a given atom, defined by the function a(x), is identical to a single
> atom of the type a(x)—in other words, if there exists a single a ∈ A such
> that for every x ∈ A we have α(x) = a(x) = Id(a, x)—we will say that the
> atom α(x) is real." (p. 250)

The **postulate of materialism** is the requirement that every atom is real
(p. 251). An *object* is a pair `(A, Id)` satisfying it. Philosophically this
is the book's anti-Deleuzian thesis: appearing cannot outrun being, and
nothing virtual hides in it.

**Finding 4: inconsistent wording.** Read literally, "there exists a single
a" demands uniqueness. But on the next page Badiou says the opposite:

> "It does not follow from this that two ontologically different elements a
> and b prescribe different atoms." (p. 251)

He then proves P.2 (p. 252): `a` and `b` prescribe the same atom exactly when
`Ea = Eb = Id(a, b)`. So distinct elements can prescribe one atom, and the
uniqueness reading would make most objects fail the postulate. We formalize
"real" as *existence* of a prescribing element (`Appearing.IsReal`), which is
clearly what he intends. P.2 is proved as `Appearing.P2`.

---

## 4. Atomic logic (Book III, Section 3, §§7–11)

### 4.1 Localization, compatibility, order

Badiou now defines three relations between elements of an object.

- **Localization** (p. 253): `(a ⌠ p)(x) := a(x) ∩ p`, "what `a` is worth at
  degree `p`". It is again an atom (`loc_isAtom`). Under the postulate it is
  prescribed by some element, which Badiou writes `b = a ⌠ p` (p. 254).
- **Compatibility** (p. 255): `a ‡ b` iff `a ⌠ Eb = b ⌠ Ea`, meaning each,
  localized on the other's existence, gives the same atom. **P.3** (p. 256,
  with the converse in the appendix, pp. 271–273) says this is equivalent to
  `Ea ∩ Eb ≤ Id(a, b)`: compatible elements "coexist in the exact measure
  that they are identical".
- **Order** (p. 257): `a < b` iff `Ea = Id(a, b)`. **P.4** shows this is
  equivalent to `a ‡ b` together with `Ea ≤ Eb`, and checks reflexivity,
  transitivity and antisymmetry. **P.5** (p. 260) says two elements with a
  common upper bound are compatible.

All of these are proved in `Object.lean` (`P3`, `P4`, `Le_trans`,
`Le_antisymm`, `P5`, and `Le_iff_loc` for the localization characterization
of order from Appendix 2).

**Finding 6: `<` is a preorder.** Antisymmetry fails on elements: `a < b`
and `b < a` give only that `a` and `b` prescribe the same atom, not that
`a = b`. Badiou sees this himself: "We must be on guard here against the
ontological amphiboly" (p. 258). We record it because it matters later. Any
"unique" element defined by `<` is unique only up to this equivalence.

### 4.2 Real synthesis: P.6, lemma Ψ, P.7

**What Badiou means.** The section's goal is the *fundamental theorem of
atomic logic*, which he names P.7:

> "Given an objective region B of the support-set A of an object (A, Id), if
> the elements of B are compatible in pairs there exists an envelope ε of B
> for the ontological order-relation < defined on the object." (p. 263)

Philosophically, this answers Kant. A region of appearing whose parts agree
pairwise has a real unity in *being*, so appearing "authorizes real
syntheses" (p. 243).

The proof runs as follows. Lemma Ψ shows that `π(x) := Σ{Id(b, x) | b ∈ B}`
is an atom. The postulate then makes `π` real, prescribed by some `ε`.
Finally `ε` is shown to be the least upper bound, using lemma e(Ψ),
`Eε = Σ{Eb | b ∈ B}`.

**Formalization.** `P6`, `lemmaPsi` and `P7` in `Object.lean`. Badiou's
argument goes through essentially as written.

**Finding 3: P.6 does not need the postulate.** P.6 says that if `b ‡ b'`
then `b(x) ∩ b'(y) ≤ Id(x, y)`. Badiou introduces it as follows:

> "It is obviously constructed on the basis of the postulate of
> materialism." (p. 262)

Our proof (`Appearing.P6`) uses only Ax. Id.1–2 and P.3. In fact the
postulate is used exactly once in the whole of Book III §3, to turn the atom
`π` into an element `ε` in P.7. This sharpens the philosophical picture.
Almost all of atomic logic holds for *any* `T`-valued set, and materialism
enters only at the moment of synthesis.

**Finding 5: a citation slip.** In lemma Ψ the step
`Id(b, x) ∩ Id(b', y) ≤ Id(x, y)` is introduced with "We may therefore apply
the result contained in Proposition P.5" (p. 264). That inequality is P.6,
not P.5.

---

## 5. The transcendental functor (Scholium, pp. 277–296)

### 5.1 What Badiou claims

The scholium is the climax of Book III. Badiou now runs the analysis
"backwards", from the transcendental to the object. For each degree `p` he
takes the *existential stratum* of elements that exist exactly to degree
`p`:

> F_A(p) = {x / x ∈ A and Ex = p} (p. 289)

If `q ≤ p` and `y ∈ F_A(p)`, the localization `y ⌠ q` lands in `F_A(q)`
(p. 290). He presents this as a restriction map, so that `F_A` looks like a
presheaf on `T`.

He then poses a gluing problem. A *territory* of `p` is a set `Θ ⊆ T` with
`ΣΘ = p`. A *coherent projective representation* picks, for each `q ∈ Θ`, an
element `x_q` with `E x_q = q`, such that the chosen elements are pairwise
compatible. His theorem, the "complete form of the onto-logy of worlds",
says:

> "Under these conditions, there always exists only one element ε of
> F_A(p)—p being the envelope of Θ—which is such that, for every q ∈ Θ, the
> localization of ε on q is uniformly equal to the element x_q of the
> coherent representation, that is ε ⌠ q = x_q." (p. 294)

He concludes: "Mathematicians, those unconscious ontologists, will say that
the transcendental functor F_A is a 'sheaf'" (p. 295), and finally, "A world,
as a site of being-there, is a Grothendieck topos" (p. 295).

### 5.2 What we proved

`Functor.lean` contains the following.

- `lemmaD`: `E(a ⌠ p) = Ea ∩ p` (appendix, used p. 290).
- `lemmaB`: `(a ⌠ q) ⌠ q' = a ⌠ (q ∩ q')` (appendix, used p. 293).
- `restriction`: under the postulate, for `y ∈ F(p)` and `q ≤ p` some
  element of `F(q)` realizes `y ⌠ q`.
- `compat_iff_matching`: Badiou's coherence condition `x_q ‡ x_q'` is
  *exactly* the standard sheaf-theoretic matching condition
  `x_q ⌠ (q ∩ q') = x_q' ⌠ (q ∩ q')`. This confirms that his definition is
  the right one.
- `complete_form`: under the postulate, there is an `ε` with `Eε = p`,
  `ε ⌠ q = x_q` for every `q ∈ Θ`, and `ε` the `<`-envelope of the `x_q`.
  Moreover, **any two such ε prescribe the same atom.**

So existence holds exactly as Badiou says, and his two-step proof (pp.
294–295) goes through.

### 5.3 Finding 1: the uniqueness claim is false as stated

Badiou claims there is "only one element ε". This is false. Here is the
counterexample, machine-checked as `Counterexample.not_unique`.

- Take the simplest transcendental, `T = {false, true}` (Lean's `Prop`).
- Take `A = {0, 1, 2}` with `Id(x, y)` true exactly when neither `x` nor `y`
  is `2`. So `0` and `1` exist fully and appear absolutely identical, while
  `2` does not exist at all.
- This object satisfies the postulate of materialism
  (`Counterexample.materialist`). Its only atoms are `Id(0, -)` and the
  empty atom `Id(2, -)`.
- Take `p = true`, the territory `Θ = {true}`, and the representation
  `x_true = 0`.
- Then `ε = 0` and `ε = 1` both satisfy every condition of the theorem, and
  `0 ≠ 1`.

Philosophically, this is the "ontological amphiboly" again. Two
ontologically distinct beings can be indistinguishable in a world, and then
appearing cannot pick one of them out. Badiou guarded against the amphiboly
when proving P.4 but forgot it here. The correct statement, which we prove,
is uniqueness *up to prescribing the same atom*.

### 5.4 Finding 2: `F_A` is not yet a sheaf

For `F_A` to be a presheaf, restriction must be a *function*
`F_A(p) → F_A(q)`. But the postulate only says that *some* element realizes
`y ⌠ q`, and the counterexample shows there can be several. So
"`y ↦ y ⌠ q`" does not define a function on elements, and `F_A` is not a
presheaf of sets on `A`, let alone a sheaf.

The repair is standard. Replace `A` by its quotient under "prescribes the same
atom", or equivalently work with atoms directly. On the quotient,
restriction is a function, lemma B gives functoriality, and our
`complete_form` gives existence and uniqueness of gluings. In other words,
the theorem Badiou wants is true for the quotient object, which is what the
Fourman–Scott correspondence between complete `T`-sets and sheaves on `T`
would predict.

Badiou never performs this quotient, and his sentence "the transcendental
functor F_A is a 'sheaf'" is not literally correct for `F_A` as he defines
it. This is closely related to the gap Veilahti identifies in Badiou's
treatment of the scholium (Veilahti, "Alain Badiou's Mistake",
arXiv:1301.1203). Our formalization pins it down precisely: the gap is the
missing quotient, and with it the missing uniqueness.

---

## 6. Repairing the scholium: the sheaf of atoms

Section 5 showed that `F_A` is not a presheaf on elements. The natural repair
is to work with atoms instead of elements. `Sheaf.lean` does this, and the
result changes how the postulate of materialism should be read.

**Construction.** Call the *extent* of an atom `α` the envelope
`Σ_x α(x)`. For a real atom `Id(a, -)` the extent is exactly `Ea`
(`extent_atomOf`). Let `Sec(p)` be the atoms of extent `p`, and let
restriction to `q ≤ p` be localization, `α ↦ α ∩ q`.

**What we proved.**

- Restriction sends `Sec(p)` into `Sec(q)` (`res_mem`), is the identity at
  `p`, and composes correctly (`res_self`, `res_res`). So `Sec` is a presheaf
  on `T`.
- **Sheaf condition** (`sheaf_condition`): for every territory `Θ` of `p`
  and every matching family of atoms `s_q ∈ Sec(q)`, there is *exactly one*
  atom over `p` restricting to each `s_q`. Here uniqueness is genuine,
  because atoms are functions and have no "amphiboly".
- **No postulate is used.** Every `T`-valued set, materialist or not, carries
  this sheaf of atoms.
- **What the postulate adds** (`materialist_iff_sections`): the postulate of
  materialism holds exactly when every section over every `p` is `Id(a, -)`
  for some `a` with `Ea = p`.

**Interpretation.** Badiou presents the sheaf structure as a consequence of
materialism: "Mathematicians, those unconscious ontologists, will say that
the transcendental functor F_A is a 'sheaf'" (p. 295). The formalization
says otherwise. The sheaf is there in any case, as the sheaf of atoms of
appearing. Materialism is the further claim that this sheaf is *exhausted by
being*: every section of appearing is prescribed by an actual element. In
the standard theory of `Ω`-sets this is the definition of a *complete*
`Ω`-set (Fourman–Scott), with atoms in the role of singletons. So the
postulate of materialism is precisely a completeness axiom, and Badiou's
"onto-logy of worlds" is the familiar equivalence between complete `Ω`-sets
and sheaves.

This also locates the philosophical weight of the postulate. It does no
work in atomic logic (P.1–P.6), and it does no work in producing the sheaf.
It does exactly one thing: it guarantees that the sheaf has enough elements.

---

## 7. Relations and the ontology of worlds (Book IV)

### 7.1 Every world is infinite, but not "inaccessible"

**What Badiou claims.** Ontologically a world `m` is a set. Badiou requires
it to be transitive, closed under *dissemination* (`A ∈ m → ⋃A ∈ m`, p. 332)
and closed under *totalization* (`A ∈ m → P(A) ∈ m`, p. 333). From these he
argues that no element is as large as the world, that every world is
infinite, and finally that

> "the magnitude of any world whatever is only measurable by an inaccessible
> infinite cardinal." (p. 334)

**What we proved** (`Worlds.lean`, using Mathlib's ZFC sets).

- `card_lt_of_mem`: every element of a closed world is strictly smaller than
  the world. Badiou's Cantor argument (p. 333) is correct.
- `two_pow_card_lt`: even `2^|A|` stays below `|m|`.
- `aleph0_le_card`: a nonempty closed world is infinite. Correct.
- `not_inaccessible_vonNeumann` (**Finding 7**): the set `V_(ω+ω)` is
  transitive and closed under `⋃` and `P`, but its cardinality `ℶ_ω` is not
  inaccessible.

**Why the claim fails.** An inaccessible cardinal must be a strong limit
(closed under `2^x`) *and* regular (not a limit of fewer smaller cardinals).
Badiou's argument gives something like the first property. Nothing in his
closure conditions gives the second. `ℶ_ω` is the limit of the countable
sequence `ℶ_0, ℶ_1, ℶ_2, …`, so it is singular. Regularity would need an
extra closure condition, such as the axiom of replacement holding inside the
world, which Badiou does not impose. His informal gloss, that one cannot
"construct" the world's size from below or above (p. 334), is a description
of strong-limit cardinals, not of inaccessible ones.

Badiou also calls `ℵ0` inaccessible (p. 335). That is a matter of
convention (most authors require inaccessibles to be uncountable), so we do
not count it as an error.

### 7.2 Relations

**What Badiou means.** A relation from `(A, α)` to `(B, β)` is a function
`ρ : A → B` that conserves existence and localization (p. 337):

> Eρ(a) = Ea,   ρ(a ⌠ p) = ρ(a) ⌠ p

Because `a ⌠ p` names an atom, we read the second condition as: whenever
`b` realizes `a ⌠ p`, `ρ(b)` realizes `ρ(a) ⌠ p` (`Relation` in
`Relation.lean`).

**What we proved.**

- **P.8** (p. 338), "a relation does not create difference":
  `α(a, b) ≤ β(ρ(a), ρ(b))`. **Finding 10:** the proof needs an element
  realizing `a ⌠ α(a, b)`, which only the postulate of materialism supplies.
  Badiou's derivation applies `ρ` to "`a ⌠ α(a, b)`" as if it were an
  element, which hides this dependence. Since relations are always between
  objects, the theorem stands, but the postulate is doing silent work.
- **P.9** and **P.10** (p. 339): relations conserve compatibility and order.
- Every relation sends inexistent elements to inexistent elements.

### 7.3 The proper inexistent

Badiou shows that every object has an element of existence `µ`, which he
calls *the* proper inexistent `∅_A` (pp. 341–343). We prove existence under
the postulate (`exists_inexistent`) and that all inexistents prescribe the
same null atom (`inexistent_atom`). But the definite article is not
justified: `twoInexistents_spec` gives a materialist object with two
distinct inexistent elements (**Finding 9**).

### 7.4 The second constitutive thesis of materialism

**What Badiou claims.** Every relation is *universally exposed*: its graph
`F_ρ = {(a, ρ(a))}` is itself an object, with relations `f` and `g` to `A`
and `B`, through which every other such diagram factors uniquely
(pp. 340–341, proved in the appendix, pp. 345–352). He calls a world with
this property *logically complete* and the theorem the "second constitutive
thesis of materialism".

**What we proved.** The graph with identity `υ = α ∩ β` (`graphApp`) is an
object (`graph_materialist`, Lemma 4). The projections are relations (`fst`,
`snd`, Lemma 5). The universal property holds with a unique factorization
(`universal`, Lemma 6). The theorem is correct.

**Finding 9 again.** In Lemma 4, after showing the graph's atoms are real,
Badiou adds that the prescribing element must be unique, and argues as
follows. If another element `(d, ρ(d))` prescribed the same atom, then
`c` and `d` would agree on every degree of identity, and so "within the
world, c and d appear identical. Uniqueness is thereby demonstrated"
(p. 349). Appearing identical is not being identical. Uniqueness is not
needed for the theorem, and the step is invalid. It is the clearest single
instance of the element/atom conflation.

---

## 8. Is a world a Grothendieck topos?

**What Badiou claims.** The scholium ends:

> "A world, as a site of being-there, is a Grothendieck topos." (p. 295)

The natural precise reading is that the category whose objects are his
objects (materialist `T`-sets) and whose morphisms are his relations (Book
IV) is a Grothendieck topos.

**What we proved** (`Topos.lean`, **Finding 11**). As defined, this
category is not a topos, because it has no initial object. Every topos has
one. The theorem `no_initial_object` holds for every transcendental `T`:
for every object `I` there is an object `B` with two distinct relations
`I → B`.

**The argument.** By the postulate, `I` has an inexistent element `z`
(Section 7.3). Let `B` be `I` with one extra inexistent point `∗` added
(`withInexistent`); it still satisfies the postulate. The inclusion
`I → B` is a relation. So is the map that agrees with the inclusion except
that it sends `z` to `∗`. Both inexistents prescribe the same null atom, so
no condition on relations can tell the two maps apart, yet they are
different functions.

**Interpretation.** This is the element/atom conflation once more, now at
the level of the whole world. Appearing cannot distinguish two inexistents,
but Badiou's morphisms are functions on elements, so they can. The repair is
the one from Section 6: identify elements that prescribe the same atom.
After that identification, objects correspond to sheaves of atoms, and the
expected statement, that the category is equivalent to sheaves on `T`, is
the classical Fourman–Scott theorem. Badiou's conclusion is right in spirit
but false for the category he actually defines.

---

## 9. Interpretive choices and how much depends on them

Lean checks that the proofs follow from the definitions. It cannot check
that the definitions mean what Badiou means. This section lists every place
where the translation needed a judgment call, the alternative readings, and
which findings survive each.

| Choice | Our reading | Alternative | Findings affected |
|--------|-------------|-------------|-------------------|
| Transcendental | A frame (complete Heyting algebra) | None; Badiou's four axioms are exactly the frame axioms | None |
| "Real atom" (p. 250) | Prescribed by *some* element | Prescribed by a *unique* element, as worded | Under the alternative, almost no object satisfies the postulate, so Book III collapses. This is why we read it as existence (Finding 4). |
| `b = a ⌠ p` (p. 254) and `ρ(a ⌠ p) = ρ(a) ⌠ p` (p. 337) | Statements about atoms: any element realizing the left atom is sent to one realizing the right | Badiou intends a *chosen* element `a ⌠ p` | Under the alternative one needs a choice function, which Badiou never specifies. Findings 1, 9 and 11 do not depend on this; Finding 10 does. |
| "Element" in "only one element ε" (p. 294) and "the proper inexistent" | An element of the underlying set `A` | An atom, i.e. an element up to "appears identical" | Under the alternative, Findings 1 and 9 become correct statements; we then prove them (`complete_form`, `inexistent_atom`). But the alternative contradicts the text on p. 349, where Badiou explicitly argues from atom equality to element uniqueness. |
| Morphisms of a world (p. 295) | Badiou's relations (Book IV) | Relations up to same-atom equivalence | Finding 11 holds for the literal reading. Under the alternative, the expected topos result should hold (Next steps). |
| World (Book IV §3.1) | Transitive set closed under `⋃` and `P` | A model of ZFC, or a `V_κ` | Finding 7 holds for the stated conditions. Under the alternative, inaccessibility is the standard result, but Badiou does not assume it. |

Findings 2, 3, 5, 6 and 7 do not depend on any choice in this table. The
rest depend only on taking Badiou's word "element" to mean an element.

### 9.1 Testing the literal reading of "real atom"

The most consequential choice is the second row. `Strict.lean` formalizes
the literal reading, the **strict postulate**: every atom is prescribed by
*exactly one* element. Under it:

- elements that appear identical are equal (`strict_injective`,
  `strict_eq_iff`);
- the gluing element in the complete form of the onto-logy of worlds is
  unique (`strict_complete_form_unique`), so Finding 1 disappears;
- the proper inexistent is unique (`strict_inexistent_unique`), so
  Finding 9 disappears;
- the one-point inexistent object is initial among strict objects
  (`strict_initial`), so the obstruction behind Finding 11 disappears.

So there is a consistent reading under which Badiou's later uniqueness
claims are true. Its price is exactly the denial of his own remark on
p. 251: under the strict postulate, no two distinct elements can ever
appear absolutely identical in any world. His example of two "typical"
anarchists who prescribe the same atom becomes impossible.

The precise verdict, then, is that Badiou's text is **inconsistent between
p. 251 and pp. 294, 342 and 349**. Either reading of the postulate makes one
half of the book wrong. The existence reading keeps Book III intact and
makes the uniqueness claims false. The strict reading makes the uniqueness
claims true and contradicts p. 251. Lean now checks both branches.

---

## 10. Next steps

1. **Formalize the remaining alternative readings** in the table above
   (the strict postulate is done; see §9.1).
2. **Prove the repaired topos claim.** Quotient by same atom and prove that
   the resulting category is equivalent to sheaves on `T`, using Mathlib's
   `CategoryTheory.Sites`.
3. **Split the postulate.** Veilahti argues the postulate bundles two
   assumptions. Test which results need which half.

---

## Appendix: map from the text to the Lean code

| Badiou | Page | Lean |
|--------|------|------|
| Transcendental | 153–171 | `[Order.Frame T]`, `Transcendental.lean` |
| P.0 | 162 | `P0` |
| Function of appearing, Ax. Id.1–2 | 243–244 | `Appearing` |
| Existence `Ex` | 246 | `Appearing.E` |
| P.1 | 247 | `Appearing.P1` |
| Atom, Ax. α.1–2 | 248–249 | `Appearing.IsAtom` |
| Real atom, postulate | 250–251 | `IsReal`, `Materialist` |
| P.2 | 252 | `Appearing.P2` |
| Localization `a ⌠ p` | 253 | `Appearing.loc` |
| Compatibility `‡`, P.3 | 255–256, 271–273 | `Compat`, `P3` |
| Order `<`, P.4 | 257–259 | `Le`, `P4`, `Le_trans`, `Le_antisymm` |
| P.5 | 260 | `P5` |
| `<` via localization | 260–261, 273–275 | `Le_iff_loc` |
| P.6 | 262, 275–276 | `P6` |
| Lemma Ψ | 263–265 | `lemmaPsi` |
| P.7 and lemma e(Ψ) | 263–266 | `P7` |
| Transcendental functor `F_A` | 289 | `Appearing.F` |
| Lemmas D and B | 290, 293 | `lemmaD`, `lemmaB` |
| Complete form of the onto-logy of worlds | 294 | `complete_form` |
| Counterexample to uniqueness | — | `Counterexample.not_unique` |
| Reverse, dependence | 167–172 | `reverse`, `dependence` |
| Classical worlds | 183–190 | `classical_tfae` |
| Sheaf of atoms (repair) | — | `Sec`, `sheaf_condition`, `materialist_iff_sections` |
| Closure of worlds | 331–335 | `IsClosedWorld`, `card_lt_of_mem`, `aleph0_le_card` |
| Counterexample to inaccessibility | — | `not_inaccessible_vonNeumann` |
| Relation, P.8–P.10 | 336–339 | `Relation`, `P8`, `P9`, `P10` |
| Proper inexistent | 341–343 | `exists_inexistent`, `twoInexistents_spec` |
| Universal exposure | 345–352 | `graphApp`, `graph_materialist`, `universal` |
| World as topos | 295 | `no_initial_object` |
| Strict reading of the postulate | 250–251 | `StrictMaterialist`, `strict_initial` |
