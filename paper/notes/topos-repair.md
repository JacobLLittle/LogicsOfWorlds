*Folded into paper.md, Section 11.3 (2026-12-15).*

# Note for the editor: the repaired topos claim is now complete

**Badiou's claim.** "A world, as a site of being-there, is a Grothendieck
topos." (p. 295)

**Status before this note.** As defined, the claim is false: the category of
objects and relations has no initial object (Finding 11, `Topos.lean`,
`no_initial_object`). Taken up to atoms, objects embed fully, faithfully and
functorially into sheaves on `T` (`Repair.lean`; see §8.1 of the old draft).

**New result (`Completion.lean`).** The remaining half, essential
surjectivity, is now proved: every sheaf on the transcendental comes from one
of Badiou's objects.

- `FrameSheaf`: a sheaf of sets on the frame `T`, stated elementarily
  (restriction maps, locality, gluing over arbitrary covers).
- `FrameSheaf.toAppearing`: from a sheaf `F`, build an object whose elements
  are all sections `(p, s)`, with `Id((p, s), (q, t))` the largest degree on
  which `s` and `t` agree. This satisfies Badiou's axioms Id.1 and Id.2.
- `E_eq`: the existence of a section is its degree, `E(p, s) = p`.
- `materialist`: **the postulate of materialism holds** for this object.
  Every atom is prescribed by a section, built by gluing the restrictions
  `x|α(x)`. This is the precise sense in which "every atom is real" is the
  sheaf gluing condition.
- `toSec_injective`, `toSec_surjective`, `toSec_res`: the atoms of extent
  `p` of this object correspond bijectively and naturally to `F(p)`. So the
  sheaf of atoms of the object is isomorphic to `F`.

**Verdict on p. 295.** Combining `Repair.lean` and `Completion.lean`:
Badiou's objects and relations, *after identifying elements and relations
that agree up to atoms*, form a category equivalent to sheaves on `T`, which
is a Grothendieck topos. Without that identification the claim is false
(Finding 11). The theorem Badiou wants is the classical Fourman–Scott
equivalence between complete `Ω`-sets and sheaves; his postulate of
materialism is exactly the completeness condition.

**Caveat on form.** The equivalence is proved as its components (full,
faithful up to atoms, functorial, essentially surjective) in elementary
form. It is not yet packaged as a Mathlib `CategoryTheory.Equivalence` with
Mathlib's `Sheaf` on the canonical Grothendieck topology.
