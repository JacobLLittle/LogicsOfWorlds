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
| 11 | Inside one transcendental indexing every singularity satisfies the law that defines a *weak* singularity, and a strong singularity forces `M = µ`. The event needs a second state of the world, which the formal exposition never writes down. | pp. 393–395 | Acknowledged in prose; the table hides it |
| 12 | The definition of "fact" (`EA ≠ M`) admits `EA = µ`, and such a "fact" sublates the inexistent. The definition needs `µ < EA < M`. | pp. 392–393 | Definitional gap |
| 13 | In a non-Boolean transcendental the table's last column gives `µ` for facts as well as weak singularities. | p. 395 | Observation |
| 14 | "Another element … whose value of existence was p ≠ µ" must die after an event (pp. 379, 395) only if the proper inexistent was unique as an element. With two inexistents there is an event with no death at all. | pp. 379, 395 | Real gap; same root as Finding 9 |
| 15 | Even with a unique inexistent, the death forced by an event can be the site's own; destruction of anything else needs an extra premise. | pp. 379, 395–396 | Overstatement |

Findings 1, 4, 6, 9 and 14 share one root. Badiou repeatedly treats two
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

## 8. The four forms of change (Book V)

### 8.1 What Badiou is after

Books II–IV describe a world as a stable system of appearing. An object is
a multiple `A` indexed on the transcendental `T`, and everything that
happens to it is already measured by that indexing. Book V asks how such a
world can *really* change, and its opening answer is that neither of the two
discourses built so far can say it:

> "To put it bluntly: the thinking of change or of singularity is neither
> ontological nor transcendental." (p. 357)

Ontology (set theory) is immobile; the logic of appearing absorbs every
variation into the world's own rules. Badiou names that absorbed variation
*modification*:

> "We will call 'modification' the rule-governed appearing of intensive
> variations which a transcendental authorizes in the world of which it is
> the transcendental." (p. 359)

Real change therefore needs "an exception both to the axioms of the
multiple and to the transcendental constitution of objects and relations"
(p. 360). Badiou's candidate is the **site**: a multiple that, for an
instant, counts among its own elements.

> "In what concerns the thinking of its pure being, a site is simply a
> multiple to which it happens that it is an element of itself." (p. 366)

His running examples are March 18, 1871, the day the people of Paris stopped
the army from seizing the National Guard's cannons, which became the first
day of the Paris Commune; and the love of Julie and Saint-Preux in
Rousseau's *The New Heloise*. In each case something appears that is
also the support of its own appearing: "March 18" names a day and, at the
same time, a new political capacity that the day itself brings forth.

The site is only the ontological half. How much change a site produces
depends on how intensely it exists and on what it makes exist. Badiou
grades it in three steps (pp. 372–377, formal version pp. 391–394):

- A **fact** is a site whose existence is not maximal: "We will call fact a
  site whose intensity of existence is not maximal" (p. 372). The Central
  Committee's last manifesto of May 23, 1871, posted on a few walls during
  the massacres, is his example: a genuine site, but existentially weak.
- A **singularity** is a site that exists maximally, `EA = M` (p. 372).
- A singularity is **strong**, an **event**, when its consequences also
  exist maximally. Badiou measures this by its effect on the *proper
  inexistent* `ØA` of the object (Book IV), the element that exists to
  degree zero. For the Commune, these are the workers, who were politically
  nothing on March 17 and governed Paris on March 19:

> "We will say that this site is a 'strong singularity' or an 'event' if
> the value of the entailment of the (nil) value of its proper inexistent by
> the (maximal) value of the site is itself maximal." (p. 377)

Formally (p. 394), using Book II's dependence `p ⇒ q`, the envelope of all
`t` with `p ∩ t ≤ q`:

> "we call event the appearance/disappearance of the site A provided that
> this site is a singularity, that is EA = M, which really affects the
> proper inexistent of the object, that is (EA ⇒ EØA) = M." (p. 394)

The consequence of an event is that the inexistent comes to exist
absolutely ("We have been nought, we shall be all", p. 394). Because every
object must still have a proper inexistent, Badiou concludes that something
else must die:

> "it is necessary that another element of A, whose value of existence was
> p, with p ≠ µ, comes to occupy the position of the inexistent." (p. 395)

He sums this up as "The opening of a space of creation requires
destruction" (p. 396), and collects everything in a *Table of the forms of
change* (p. 395):

| Change | Is A a site? | `EA` | `EA ⇒ EØA` |
|--------|--------------|------|-------------|
| Modification | no | not evaluated | no value |
| Fact | yes | `p < M` | `¬p` |
| Weak singularity | yes | `M` | `µ` |
| Strong singularity (event) | yes | `M` | `M` (subversion of the rule) |

Badiou also warns that the formal exposition of Book V has a different
status from that of Books II–IV. It is "a kind of recapitulation, or
non-interpretable summary, of the conceptual exposition" (p. 390), not a
deductive theory. That makes it all the more interesting to see which of
its claims are in fact theorems.

### 8.2 The site cannot be formalized literally

`BookV/Site.lean` works in Mathlib's `ZFSet`, a model of ZFC inside Lean.

- `no_site`: no set belongs to itself. This is Badiou's own point: "The
  notation A ∈ A is that of an ontological (mathematical) impossibility"
  (p. 391).
- `no_evental_multiple`: the matheme of the event from *Being and Event*,
  `e = {x ∈ X} ∪ {e}`, has no solution in ZF.
- `site_not_stable`: the only way to put `A` among its own elements is to
  pass to the new set `A ∪ {A}`, which is never `A`. This is a precise
  version of "Self-belonging annuls itself as soon as it is forced"
  (p. 391).

Lean's own type theory, like ZF, has no self-membership. So in the rest of
the formalization a site is an object `(A, Id)` with a designated element
`s : A` that plays the role of `A` among its own elements. Nothing in Book
V's formal reasoning uses more than this: every formula is about the single
degree `EA = Id(s, s)`.

### 8.3 The table, inside one world

`BookV/Change.lean` defines consequence between elements
(`conseq x y := Ex ⇒ Ey`, p. 370), *real affection*
(`ReallyAffects x y :↔ (Ex ⇒ Ey) = M`, p. 392), modification, fact,
singularity and strong singularity, and checks every line of the table.

- `reallyAffects_iff`: real affection is just `Ex ≤ Ey`. It is reflexive
  and transitive.
- `registersModification_of_E_ne_top`: any element that does not exist
  maximally registers a modification with every other element. This is the
  formal content of "modification = objectivation" (p. 391).
- `sublationValue_eq_compl`: for the inexistent, `EA ⇒ EØA = ¬EA` for any
  site. The rows of the table are instances: `table_fact` gives `¬p`
  (footnote *), `table_singularity` gives `µ` (footnote **).
- `fact_affects_iff`: a fact of degree `p` really affects exactly the
  elements with `Ex ≥ p` ("a simple fact only really affects those beings
  whose intensity of existence is superior to its own", p. 392).
- `singularity_affects_iff`: a singularity really affects exactly the
  elements that exist maximally (p. 393).
- `no_strong_singularity`: inside one indexing, a strong singularity
  forces `M = µ`, so in any nontrivial transcendental there is none
  (`not_isStrongSingularity`).

All of this is correct, and the last item is something Badiou says himself:
"If A is a singularity—and not just a fact—the equation is also formally
impossible. But in this case, it may be that the existential power of the
singularity subverts the regime of the possible" (p. 393).

**Finding 11: inside one world, every singularity is weak.** Badiou
defines a weak singularity as one "that leaves unchanged the logical law
'(EA ⇒ Ex) = M if and only if Ex = M'" (p. 393). `singularity_affects_iff`
shows that *every* singularity satisfies this law, because it is a law of
Heyting algebras. So the distinction between weak and strong cannot be drawn
inside a single transcendental indexing. Badiou is aware that the event is
"formally impossible", but the table presents strong singularity as a fourth
row on a par with the others. For it to be a definition rather than a
contradiction, the formal exposition needs a second state of the world,
which Badiou describes in words ("logic takes back its rights", p. 394) but
never writes down. Section 8.4 supplies it.

**Finding 12: a fact must have nonzero existence.** Badiou defines a fact
by `EA = p` with `p ≠ M` (p. 392). That allows `p = µ`, and then
`EA ⇒ EØA = µ ⇒ µ = M`: a nil "fact" sublates the inexistent
(`nil_site_sublates`). Badiou excludes this case in prose ("contrary to the
hypothesis (existence of a site)", p. 393), and `fact_not_sublates` proves
his claim once `EA ≠ µ` is assumed. The definition should read
`µ < p < M`.

**Finding 13: the third column separates facts from weak singularities only
in Boolean worlds.** In a Boolean transcendental, `¬p ≠ µ` whenever
`p ≠ M`, so the value `EA ⇒ EØA` tells a fact from a singularity. But in
a linearly ordered transcendental, such as a scale of degrees in `[0, 1]`,
every nonzero degree has reverse `µ` (`compl_eq_bot_of_ne_bot`), so a fact
and a weak singularity have the same value `µ` (`table_fact_linear`). The
classification rests entirely on `EA`. This is not an error, since Badiou
classifies by `EA` first, but the table suggests that the third column adds
information it does not add in general.

### 8.4 The event as a passage between two indexings

`BookV/Event.lean` makes the second state explicit. A `Change` of `A`
consists of two indexings of the same multiple on the same transcendental,
`before` (the world at the flash of the site) and `after` (once the site has
vanished), together with the site `s` and the inexistent `Ø` of `before`.
The sublation equation compares the site's existence at the flash with the
inexistent's existence afterwards: `E_before(s) ⇒ E_after(Ø) = M`. This is
our reading, not Badiou's text, and the code marks it with a NOTE. It is
the reading that his own prose suggests: "The inexistent was
transcendentally evaluated by the minimum; it is now, in its post-evental
figure, evaluated by the maximum" (p. 394).

With this reading the theory becomes consistent, and most of Badiou's
claims become theorems.

- `IsEvent.absolutizes` and `isEvent_iff`: an event is exactly a singularity
  after which the inexistent exists maximally. This is "the existential
  absolutization of the inexistent" (p. 394).
- `IsEvent.exists_new_inexistent`: if the world after the event obeys the
  postulate of materialism, some *other* element is now inexistent, and it
  is absolutely different from everything, `Id(δ, x) = µ` for every `x`.
  This is Badiou's "there where existence now stands, the inexistent must
  return" (p. 378) and his computation on pp. 395–396.
- `IsEvent.destruction`: if, in addition, `Ø` was the *only* element of
  existence `µ` before the event, then some element dies: it passes from
  `Eδ = p ≠ µ` to `Eδ = µ`. `IsEvent.not_enrichment` restates this as
  "creation requires destruction": no event leaves every element at least as
  existent as before.
- `Swap.isEvent`: events exist. With `A = {Ø, s}` and the two-valued
  transcendental, take `s` existing and `Ø` inexistent before, and the
  reverse after. Both indexings satisfy the postulate, and the change is an
  event. So, unlike the one-world reading, the two-indexing reading is
  consistent.

Two further claims do not survive.

**Finding 14: destruction needs a unique inexistent, and Book IV does not
supply one.** The argument on p. 395 assumes that, before the event, `ØA`
was the only element with existence `µ`. Book IV proves only that all
inexistents prescribe the same atom, and Finding 9 shows that there can be
several. With several, the event need not destroy anything. `NoDeath`
checks the example: `A = {Ø, Ø', s}`, where before the event `Ø` and `Ø'`
both inexist (they are transcendentally identical but ontologically
distinct), and after it `Ø` and `s` exist while `Ø'` inexists. Both
indexings satisfy the postulate and the change is an event, yet
`no_death` shows that no element passes from positive existence to `µ`.
The element that "comes to occupy the position of the inexistent" already
inexisted. This is the same element/atom conflation behind Findings 1, 4, 6
and 9, now with a philosophical cost: the link between creation and
destruction, which Badiou presents as necessary, holds only under an
assumption that his own Book IV cannot provide.

**Finding 15: what dies can be the site itself.** Even when the inexistent
is unique, the formalism forces only *some* death, and in `Swap` the only
element that dies is the site (`only_site_dies`). That fits Badiou's remark
that the event "consumes its own power in this existential transfiguration"
(p. 378), but not his examples of destruction, which strike something else:
"the political subordination of the workers and the people" (p. 379).
`IsEvent.destruction_beyond_site` gives the extra premise that makes the
stronger claim true: if the site keeps some existence after the event, the
element that dies is neither the site nor the inexistent.

**An open door: partial sublation.** In the two-indexing reading, a fact of
degree `p` satisfies the sublation equation as soon as the inexistent rises
to at least `p` (`fact_partial_sublation`). Badiou rules this out by
stipulation: a fact "behaves like a modification" (p. 393), so it is to be
evaluated inside one indexing. The formalism suggests a graded family of
changes between fact and event, measured by how far the inexistent rises,
that Badiou's four-row table does not contain.

### 8.5 Summary

Badiou's own description of Book V's formalism is accurate: it is a
summary rather than a theory. Once the event is read as a passage between
two indexings, the summary becomes a small theory with real theorems: the
absolutization of the inexistent, the return of the inexistent elsewhere,
and the necessity of destruction. The last of these depends on the
uniqueness of the proper inexistent, which fails, and even when it holds the
destruction may be nothing more than the vanishing of the site.

---

## 9. Next steps

1. **Express the sheaf in Mathlib's category theory.** Make `Sec` a functor
   `Tᵒᵖ ⥤ Type` and prove it is a sheaf for the canonical Grothendieck
   topology on the frame `T`.
2. **Test "a world is a Grothendieck topos."** With relations as morphisms,
   the plausible precise claim is that the category of objects is equivalent
   to sheaves on `T`. `materialist_iff_sections` and the universal-exposure
   theorem are the main ingredients.
3. **Split the postulate.** Veilahti argues the postulate bundles two
   assumptions. We can now state each half separately and see which results
   need which.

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
| Site, `A ∈ A` impossible | 366, 391 | `BookV.no_site`, `no_evental_multiple`, `site_not_stable` |
| Modification | 359, 390–391 | `BookV.RegistersModification` |
| Consequence, real affection | 370, 392 | `BookV.conseq`, `BookV.ReallyAffects` |
| Fact, singularity, strong singularity | 372, 392–394 | `BookV.IsFact`, `IsSingularity`, `IsStrongSingularity` |
| Table of the forms of change | 395 | `sublationValue_eq_compl`, `table_fact`, `table_singularity` |
| Strong singularity impossible in one world | 393–394 | `no_strong_singularity` |
| Event as passage between indexings | 394 | `BookV.Change`, `Change.IsEvent`, `IsEvent.absolutizes` |
| Destruction | 378–379, 395–396 | `IsEvent.destruction`, `IsEvent.not_enrichment` |
| Event without death (counterexample) | — | `BookV.NoDeath.no_death` |
| Only the site dies (example) | — | `BookV.Swap.only_site_dies` |
