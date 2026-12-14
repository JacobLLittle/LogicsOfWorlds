# Roadmap

## Milestone 1: T-sets (done)
- [x] Transcendental = `Order.Frame` (Book II §3)
- [x] Function of appearing, Ax. Id.1–2; existence `E`; P.1
- [x] Atoms (Ax. α.1–2), real atoms, postulate of materialism; P.2

## Milestone 2: Atomic logic (done)
- [x] Localization `a ⌠ p` is an atom; under the postulate it is real
- [x] Compatibility and P.3 (both directions, incl. Appendix 1)
- [x] Order `<`, P.4, P.5, the localization characterization (Appendix 2)

## Milestone 3: Real synthesis (done)
- [x] P.6, lemma Ψ, lemma e(Ψ), P.7 (fundamental theorem of atomic logic)

## Milestone 4: The transcendental functor (Scholium, pp. 277–296)
- [ ] Read the scholium's formal section (p. 289 ff.) and formalize its statement
- [ ] Build the presheaf `p ↦ {x | Ex = p}` with restriction `x ↦ x ⌠ p`
- [ ] Prove gluing (this is where Veilahti locates the gap)

## Stretch
- [ ] T-sets over a frame ≃ sheaves on the frame (Higgs / Fourman–Scott)
- [ ] Split the postulate into Veilahti's two halves and see which proofs break

## Findings so far
1. **"Real atom" wording.** Badiou defines a real atom via a *single*
   prescribing element (p. 250), but P.2 (p. 252) shows several elements can
   prescribe the same atom. Formalized as existence.
2. **P.6 does not need the postulate.** Badiou says P.6 is built on the
   postulate of materialism (p. 262). The Lean proof uses only Ax. Id.1–2 and
   P.3.
3. **Citation slip in lemma Ψ.** The step `Id(b,x) ∩ Id(b',y) ≤ Id(x,y)`
   (p. 264) is attributed to P.5; it is P.6.
4. **`<` is a preorder, not an order, on elements.** Antisymmetry only holds
   up to "prescribes the same atom" (Badiou flags this on p. 258–259).
   Consequently P.7's envelope is unique only up to that equivalence.
5. **Only P.7 uses the postulate** in Book III §3 (plus the remark that
   localizations are real). Everything else holds for arbitrary T-sets.
