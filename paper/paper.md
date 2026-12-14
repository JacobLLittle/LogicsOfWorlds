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

**Assessment.** No issues. This part is standard lattice theory, presented
correctly.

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

## 6. Next steps

1. **Build the sheaf properly.** Define the quotient of `A` by
   same-atom equivalence, make `F_A` a functor `Tᵒᵖ ⥤ Type` in Mathlib's
   category theory, and prove the sheaf condition for the canonical
   topology on the frame `T`.
2. **Test the topos claim.** Badiou's final sentence asserts that a world
   *is* a Grothendieck topos. The plausible precise version is that the
   category of objects is equivalent to sheaves on `T`. Stating that
   correctly needs a notion of morphism between objects, which Book IV
   supplies.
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
