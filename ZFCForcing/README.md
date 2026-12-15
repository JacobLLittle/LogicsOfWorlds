# ZFCForcing (vendored)

This directory is a vendored copy of the forcing core of
[`xccElephant/zfc-forcing-lean`](https://github.com/xccElephant/zfc-forcing-lean)
by Chucheng Xiang, taken at commit `4839a99fe7b0afa2ac5d9332e8f09bc7f34e6d0b`
(2026-12-09). It is released by its author under the Apache License 2.0
(see `LICENSE` in this directory; the upstream headers of
`Cohen/DeltaSystem.lean` and `Cohen/CohenForcing.lean` say MIT). None of
the mathematics in this directory is ours.

What it provides, for an arbitrary countable model `M ⊨ ZFC` (not
necessarily well-founded) given as a first-order structure:

* first-order ZFC in Mathlib's `ModelTheory` (`Syntax.lean`), with
  `Consistent T := T.IsSatisfiable` and `ZFSet ⊨ ZFC` (`Faithfulness.lean`);
* internal forcing posets, names, Kunen's weak forcing relation `Forces`,
  the definability lemma `definable_forces`, the truth lemma
  `truth_lemma`, and the generic extension `ForcingExt` with
  `forcingExt_models_ZFC` (`Forcing/`);
* chain-condition preservation of cardinals (`Forcing/Cardinals.lean`);
* Gödel's `L` and `LModel_models_CH`, `CH_consistent` (`Constructible/`);
* Cohen forcing `Add(ω, ω₂)`, its ccc, `cohen_models_not_CH` and
  `not_CH_consistent` (`Cohen/`).

Changes made when vendoring (2026-12-15):

1. Namespace and module prefix renamed from `Erdos1127` to `ZFCForcing`.
2. Only the modules needed for `Cohen.CohenForcing` were copied. The
   Erdős-problem files (`Geometry`, `Internal`, `Main`) were dropped.
3. `Faithfulness.lean` was cut before its section 4b (the `E1127_sentence`
   bridge), its `Geometry` import was removed, `ContinuumHypothesis` was
   moved into it from `Geometry.lean`, and
   `Mathlib.SetTheory.Cardinal.Continuum` was imported explicitly.
4. `Cohen/CohenForcing.lean` was parametrized by the cardinal `δ` (added
   2026-12-15 for Being and Event, Meditation 36 / Appendices 9–10, which
   speak of an arbitrary cardinal, not only `ω₂`). Added: `cohenPosetAt δ`
   (the poset of finite partial functions `δ × ω ⇀ 2`), `cohenPosetAt_ccc`,
   and `cohenAt_models_not_CH`, which says that for every cardinal `δ` of `M`
   above `ω₁` and every generic `G`, `embedG δ` is a cardinal of `M[G]`, is
   at most `𝒫(ω)^{M[G]}`, and `M[G] ⊨ ¬CH`. The proof body is the original
   one with `ω₂` replaced by `δ`. The old names `cohenPoset`, `cohenPoset_ccc`
   and `cohen_models_not_CH` are kept as the special case `δ = ω₂`; the old
   internal helpers `cohenIdx`, `cohenP`, `mem_cohenP`, `ple_cohen_iff` and
   `compat_cohen_iff` were renamed with an `At` suffix. The mathematics is
   unchanged; `not_CH_consistent` is untouched.
5. Nothing else was changed. It builds on our toolchain
   (`leanprover/lean4:v4.37.0-rc2`, Mathlib `v4.37.0-rc2`), sorry-free, and
   the main theorems depend only on `propext`, `Classical.choice`,
   `Quot.sound`.

The Being and Event file that uses it is `BeingAndEvent/Subject.lean`
(Meditations 35–36); see `paper/notes/forcing.md`.
