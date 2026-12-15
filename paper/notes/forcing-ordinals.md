*Folded into paper.md, Section 27.6 (Finding 52) (2026-12-15).*

# The generic extension adds no ordinal (Meditation 34 §6)

*Note for the paper (not yet folded in). Lean file: `BeingAndEvent/Ordinals.lean`,
on the vendored forcing library `ZFCForcing/`. It closes the open item "the
ordinals of `S(♀)` are those of `S`" left in `paper/notes/forcing.md`. Page
numbers are those of the Continuum translation (Feltham, 2005), checked against
the page images, not only the text layer.*

## 1. What Badiou says, and why it matters

At the start of the exploration of the generic extension, Badiou announces a
claim about its natural part: "One striking example of this proximity is that
the extension S(♀) does not contain any supplementary ordinal with respect to S"
(p. 384). He explains what it means: "It signifies that the *natural* part of a
generic extension remains that of the fundamental situation: extension via the
indiscernible leaves the natural multiples invariant" (p. 384). The reason this
is a claim about *nature* is Meditations 11 to 15 (formalized in
`BeingAndEvent/Nature.lean`): the natural multiples are exactly the ordinals. So
the extension, which adds artifice (the generic part `♀`, "what is least
natural", p. 384), adds no nature.

The claim is used twice more. The summary of Meditation 36 repeats it: "the part
of nature contained in the situation is the same as that contained by the generic
extension, insofar as the ordinals of the second are exactly those of the first"
(p. 428, item j). And it is load-bearing in Appendix 11. To show that an absented
cardinal `δ` needs an uncountable antichain, Badiou takes a function `f` in
`S(♀)` from an ordinal `α` onto `δ` and says: "Moreover, we know that the
ordinals of S(♀) are the same as those of S (Meditation 34, Section 6). Therefore
the ordinal α is an ordinal in S" (p. 475). Without that, `α` would have no
canonical name in `S` and the argument that follows would not start.

## 2. His proof, and where it stops

The proof is on p. 385. Suppose some ordinal belongs to `S(♀)` and not to `S`, and
take the least one, `α` (principle of minimality, Meditation 12). Then every
`β ∈ α` belongs to `S` and has a canonical name `μ(β)` whose value is `β`. The
name `μ = {⟨μ(β), ∅⟩ / β ∈ α}` has value `α`, since the minimal condition `∅`
lies in every generic part. By recurrence the nominal rank of `μ(β)` is at least
`β`, so the nominal rank of `μ` is at least `α`. Nominal ranks of names in `S`
are ordinals of `S`, and `α ∉ S`, so "there is no name, in S, of the nominal rank
α. The name μ does not belong to S, and thus the ordinal α is not named in S. Not
being named in S, it cannot belong to S(♀) because 'belonging to S(♀)' means
precisely 'being the referential value of a name which is in S'" (p. 385). The
conclusion follows: "The generic extension does not contain any ordinal which is
not already in the fundamental situation" (p. 385), and "the ordinals of the
generic extension are exactly the same as those of the fundamental situation"
(pp. 385 to 386).

The last step is a gap. The supposition "`α` belongs to `S(♀)`" gives *some* name
`ν ∈ S` with `R♀(ν) = α`. Badiou says "in fact, we know of such a name" and means
the canonical `μ`, but the supposition does not say that `ν` is `μ`. What he
shows is that `μ ∉ S`, which rules out one candidate name. For the contradiction
he needs that *every* name whose value is `α` has nominal rank at least `α`. That
is a different statement: it is the general fact that the rank of the value of a
name is bounded by the rank of the name, and the proof on p. 385 only proves its
instance for canonical names.

## 3. What Lean checks

The missing lemma is `Subject.ordinal_subset_nameRank`. Take any name `σ` and an
ordinal `β` of `S`. If some condition forces `σ = β̌` (the canonical name of `β`),
then `β` is contained in the nominal rank of `σ`. The proof is by induction on `β`
inside `S`, and is the argument Badiou makes for canonical names, run for an
arbitrary name. For `γ ∈ β` the pair `⟨γ̌, ∅⟩` is in `β̌`, so forcing `σ = β̌`
supplies a pair `⟨σ', s⟩ ∈ σ` and a condition forcing `σ' = γ̌`. By induction
`γ` is contained in the rank of `σ'`, and the rank of `σ'` is below the rank of
`σ`, so `γ` is below the rank of `σ`.

From it, `Subject.ordinals_exactly` states that an element `x` of `S(♀)` is an
ordinal of `S(♀)` if and only if it is the image `β̌` of an ordinal `β` of `S`
(`Subject.exists_ordinal_embed` is the hard direction, and the easy one is
`Subject.ordinals_persist`). Write `x = R♀(τ)` and let `θ` be the nominal rank of
`τ`. The ordinal `θ + 1` of `S` is neither the value of `τ` (that would give
`θ + 1 ⊆ θ`) nor the value of any name `π` occurring in `τ` (that would give
`θ + 1 ⊆ rank π ∈ θ`). By trichotomy in `S(♀)`, `x` is therefore below `θ + 1`,
hence equal to some `β̌` with `β ≤ θ`. The lemma is used for *all* names, which
is what the p. 385 proof lacks, and minimality of `α` is not needed.

The statement is for an arbitrary model `S ⊨ ZFC`, not only a countable
transitive one. For a countable transitive `S` it says literally that `S` and
`S(♀)` have the same ordinals, which is Badiou's claim. Both theorems depend only
on `propext`, `Classical.choice` and `Quot.sound`.

## 4. What it means

**The claim is true, and its proof is incomplete as written.** The repair is one
lemma, and it is the lemma already hiding in the phrase "the nominal rank is an
ordinal". Badiou's picture survives: extension by the indiscernible does not
change nature.

**Nature is rigid while quantity is errant.** Together with the collapse of
Appendix 10 (`CCond.exists_generic_onto`) the theorem draws a sharp line. A
cardinal `δ` of `S` can be "absented" in `S(♀)`, that is, stop being a cardinal
(p. 475), but it remains an ordinal, and no new ordinal ever appears. What
changes in the extension is the *state* of the situation: which parts of `ω₀`
exist, how many there are, which ordinals count as cardinals. The ordinals
themselves, the natural multiples, are untouched. This is the precise form of
Badiou's remark that the extension "is neither more complex nor more natural than
the situation" (p. 386).

**It does not touch "Nature does not exist".** The ordinals of `S(♀)` still form
no set (there is no set of all ordinals), so the extension has the same
non-totalizable nature as the situation.

## Proposed finding for `paper.md` (the editor decides the number)

* **Badiou's proof that the generic extension adds no ordinal is incomplete, and
  the claim is true** (p. 385; repeated pp. 428, 475). The proof shows that the
  canonical name of a would-be new ordinal is not in `S`, which rules out one
  name, not all. Lean proves the general rank bound (`ordinal_subset_nameRank`)
  and the claim for any model of ZFC (`ordinals_exactly`). Appendix 11 (p. 475)
  relies on it.
