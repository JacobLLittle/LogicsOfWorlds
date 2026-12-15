/-
Being and Event, Meditations 35–36: forcing, "the fundamental law of the
subject" (p. 410), checked over a model of ZFC with the forcing library
`ZFCForcing` (vendored, see `ZFCForcing/README.md`).

Dictionary:

* a quasi-complete situation `S` is a model `M ⊨ ZFC`; Badiou's situation is
  moreover denumerable (`[Countable M]`) and transitive (the library needs no
  well-foundedness at all, so this is more general);
* the conditions `©` are `ℙ : ForcingPoset M`. Badiou's "`π₂` dominates `π₁`"
  (`π₁ ⊂ π₂`, `π₂` says more) is `ple ℙ π₂ π₁`, and his minimal condition `∅`
  is `ℙ.one`;
* a generic part `♀` is a `G` with `IsGenericFilter ℙ G`;
* names are `PName ℙ`; the generic extension `S(♀)` is `ForcingExt ℙ hG`, into
  which `M` embeds by `embedG` (canonical names);
* `π ≡ λ` ("`π` forces `λ`") is `Forces ℙ π λ`, Kunen's forcing relation.

Findings:

1. The fundamental law (pp. 411–412) holds in both of Badiou's formulations:
   the truth lemma (`fundamental_law`) and "the relation of forcing between π
   and the statement A ... is equivalent to the veracity of the statement A in
   any generic extension S(♀) such that π ∈ ♀" (`forces_iff_forall_generic`).
   Forcing is definable in `S` (`forces_definable`). The negation clause
   (p. 415) is exactly the library's (`forces_not_iff`).
2. Of the three cases of p. 416, the first two are right, with converses
   (`forces_one_iff`, `not_forceable_iff`). The third is wrong as printed:
   a formula forced by `π` can be veridical in an extension whose generic part
   does not contain `π` (`printed_case_three_fails`). The correct third case:
   forceable but not forced by `∅` iff veridical in some extensions and
   erroneous in others (`forceable_not_forced_iff`).
3. The consistency arguments of p. 418 and the dichotomy "theorem of ontology
   or undecidable" (p. 419) check out (`not_forces_and_forces_not`,
   `consistent_of_veridical`, `theorem_or_undecidable`), and so does the
   independence of the continuum hypothesis (`CH_independent`).
4. Meditation 35, §5a: "it is not possible to modify the established veracity
   of a statement by adding to a situation a truth of that situation" (p. 406)
   is false for veracity in `S`: `CH` is veridical in a denumerable `S` and
   erroneous in a generic extension of it (`veracity_modified`). The third
   outcome of p. 407, "it will have remained undecidable ... nothing forces it
   in the truth", cannot happen for a generic truth: some condition of `♀`
   forces the statement or its negation (`generic_decides`), and the
   conditions that decide it form a domination (`decide_dense`).
5. The principle of inexistents (p. 409), in its ontological instance (a
   cardinal of `S(♀)` that belongs to `S` is a cardinal of `S`), and the
   maintenance of cardinals by Cohen's conditions (p. 426) check out
   (`principle_of_inexistents`, `cohen_maintains_cardinals`).
6. Cohen's theorem holds for every cardinal `δ` of `S` above `ω₁`, not only
   `ω₂`: there is a generic extension in which `δ` is still a cardinal and the
   set of parts of `ω₀` has at least `δ` elements (`errancy_of_excess_any`;
   "sets of conditions exist which force ... the set of parts of ω₀ to surpass
   any given cardinal", p. 428). Together with `Ordinals.lean` (the extension
   has no new ordinal), the cardinals of such an extension are exactly those of
   `S` (`cardinals_of_extension`, `cohenAt_maintains_cardinals`); the set of parts of
   `ω₀` can be made to have strictly more than `δ` elements
   (`errancy_of_excess_surpass`). The summary's wording "any given cardinal of that
   extension" has to be read as "for each cardinal of `S`, some extension": no single
   extension exceeds all of its own cardinals (`no_extension_surpasses_every_cardinal`).
-/
import BeingAndEvent.CohenConditions
import BeingAndEvent.Ordinals
import ZFCForcing.Cohen.CohenForcing
import ZFCForcing.Constructible.CH

namespace BeingAndEvent
namespace Subject

open FirstOrder FirstOrder.Language
open ZFCForcing ZFCForcing.L_ZFC ZFCForcing.Model ZFCForcing.Forcing

section Law

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] (ℙ : ForcingPoset M)

/-! ### The fundamental law (pp. 411–412) -/

/-- **The fundamental law of the subject** (pp. 411–412): "if a condition π forces
a statement on the names, then, for any generic part ♀ such that π ∈ ♀, the same
statement, this time bearing on the referential value of the names, is veridical
in the generic extension S(♀); reciprocally, if a statement is veridical in a
generic extension S(♀), there exists a condition π such that π ∈ ♀ and π forces
the statement applied to the names". -/
theorem fundamental_law {G : Set M} (hG : IsGenericFilter ℙ G) {n : ℕ}
    (φ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → PName ℙ) :
    φ.Realize Empty.elim (fun i => mkExt ℙ hG (xs i)) ↔
      ∃ p ∈ G, Forces ℙ p φ fun i => (xs i).val :=
  truth_lemma ℙ hG φ xs

/-- "The relation of forcing between π and the statement A applied to the
names is equivalent to the veracity of the statement A in any generic extension
S(♀) such that π ∈ ♀" (p. 412), for a denumerable situation. -/
theorem forces_iff_forall_generic [Countable M] {p : M} (hp : p ∈ₘ ℙ.P) {n : ℕ}
    (φ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → PName ℙ) :
    Forces ℙ p φ (fun i => (xs i).val) ↔
      ∀ (G : Set M) (hG : IsGenericFilter ℙ G), p ∈ G →
        φ.Realize Empty.elim (fun i => mkExt ℙ hG (xs i)) := by
  constructor
  · intro h G hG hpG
    exact (truth_lemma ℙ hG φ xs).2 ⟨p, hpG, h⟩
  · intro h
    refine forces_dense ℙ hp (fun i => (xs i).property) fun q hqp => ?_
    obtain ⟨G, hqG, hG⟩ := exists_generic_filter ℙ (ple_mem_left ℙ hqp)
    obtain ⟨r, hrG, hr⟩ := (truth_lemma ℙ hG φ xs).1 (h G hG (hG.upward hqG hp hqp))
    obtain ⟨s, -, hsr, hsq⟩ := hG.compat hrG hqG
    exact ⟨s, hsq, forces_le ℙ hsr hr⟩

/-- The same, for sentences. -/
theorem forces_sentence_iff [Countable M] {p : M} (hp : p ∈ₘ ℙ.P) (φ : L_ZFC.Sentence) :
    Forces ℙ p φ Fin.elim0 ↔ ∀ (G : Set M) (hG : IsGenericFilter ℙ G), p ∈ G →
      ForcingExt ℙ hG ⊨ φ := by
  constructor
  · intro h G hG hpG
    exact (truth_lemma_sentence ℙ hG φ).2 ⟨p, hpG, h⟩
  · intro h
    refine forces_dense ℙ hp (fun i => i.elim0) fun q hqp => ?_
    obtain ⟨G, hqG, hG⟩ := exists_generic_filter ℙ (ple_mem_left ℙ hqp)
    obtain ⟨r, hrG, hr⟩ := (truth_lemma_sentence ℙ hG φ).1 (h G hG (hG.upward hqG hp hqp))
    obtain ⟨s, -, hsr, hsq⟩ := hG.compat hrG hqG
    exact ⟨s, hsq, forces_le ℙ hsr hr⟩

/-- "The relation 'π forces λ' is verifiable in the situation S" (p. 412): it is
first-order definable inside `M` (the definability lemma). -/
theorem forces_definable {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) :
    Definable M (fun as : Fin (n + 1) → M => Forces ℙ (as 0) φ (fun i => as i.succ)) :=
  definable_forces ℙ φ

/-- Monotonicity: what a condition forces, every condition dominating it forces. -/
theorem forces_of_dominates {n : ℕ} {p q : M} {φ : L_ZFC.BoundedFormula Empty n}
    {xs : Fin n → M} (hqp : ple ℙ q p) (h : Forces ℙ p φ xs) : Forces ℙ q φ xs :=
  forces_le ℙ hqp h

/-! ### Negation (p. 415) and consistency (p. 418) -/

/-- **The forcing of negation** (p. 415): "we will say that π forces ¬(A) if no
condition dominating π forces A: `[π ≡ ¬(A)] ↔ [(π ⊂ π₁) → ¬(π₁ ≡ A)]`". -/
theorem forces_not_iff {n : ℕ} {p : M} {φ : L_ZFC.BoundedFormula Empty n} {xs : Fin n → M} :
    Forces ℙ p (∼φ) xs ↔ p ∈ₘ ℙ.P ∧ ∀ q, ple ℙ q p → ¬ Forces ℙ q φ xs :=
  Iff.rfl

/-- "If π₁ forces A and π₂ dominates π₁, it is ruled out that π₂ force ¬(A)"
(p. 415). -/
theorem not_forces_not_of_forces {n : ℕ} {p q : M} {φ : L_ZFC.BoundedFormula Empty n}
    {xs : Fin n → M} (hqp : ple ℙ q p) (h : Forces ℙ p φ xs) : ¬ Forces ℙ q (∼φ) xs :=
  fun hn => (forces_not_iff ℙ).1 hn |>.2 q (ple_refl ℙ (ple_mem_left ℙ hqp)) (forces_le ℙ hqp h)

/-- "This condition π₃ forces both A and ¬A ... which is a contradiction
expressed in the language of the situation S" (p. 418): no condition forces a
statement and its negation. -/
theorem not_forces_and_forces_not {n : ℕ} {p : M} {φ : L_ZFC.BoundedFormula Empty n}
    {xs : Fin n → M} : ¬ (Forces ℙ p φ xs ∧ Forces ℙ p (∼φ) xs) := fun ⟨h, hn⟩ =>
  not_forces_not_of_forces ℙ (ple_refl ℙ (forces_mem_P ℙ h)) h hn

/-- **Negation is modal, double negation is not.** Badiou: "it is possible to deny
once one is not constrained to affirm" (p. 415). For Kunen's forcing, which is
closed under density, a condition forces `¬¬A` exactly when it forces `A`.
(Badiou's own atomic forcing in Appendix 7 is not closed under density: `∅`
does not force `μ = μ`, although it holds in every extension; see
`BeingAndEvent.Series.bot_not_forces_self`.) -/
theorem forces_not_not_iff {n : ℕ} {p : M} {φ : L_ZFC.BoundedFormula Empty n} {xs : Fin n → M}
    (hp : p ∈ₘ ℙ.P) (hxs : ∀ i, IsPName ℙ (xs i)) :
    Forces ℙ p (∼∼φ) xs ↔ Forces ℙ p φ xs := by
  constructor
  · intro h
    refine forces_dense ℙ hp hxs fun q hqp => ?_
    have hq : ¬ Forces ℙ q (∼φ) xs := ((forces_not_iff ℙ).1 h).2 q hqp
    rw [forces_not_iff] at hq
    push Not at hq
    exact hq (ple_mem_left ℙ hqp)
  · intro h
    exact (forces_not_iff ℙ).2 ⟨hp, fun q hqp => not_forces_not_of_forces ℙ hqp h⟩

/-! ### The three cases (pp. 414, 416) -/

/-- **First case** (pp. 414, 416): "the formula λ, forced by ∅, is veridical in any
extension S(♀)" ("since this condition belongs to any generic part"); and
conversely. -/
theorem forces_one_iff [Countable M] {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n)
    (xs : Fin n → PName ℙ) :
    Forces ℙ ℙ.one φ (fun i => (xs i).val) ↔
      ∀ (G : Set M) (hG : IsGenericFilter ℙ G), φ.Realize Empty.elim (fun i => mkExt ℙ hG (xs i)) :=
  (forces_iff_forall_generic ℙ ℙ.one_mem φ xs).trans
    ⟨fun h G hG => h G hG hG.one_mem, fun h G hG _ => h G hG⟩

/-- **Second case** (pp. 414, 416): "the formula λ, which is not forceable (there
does not exist any π such that π ≡ λ), is not veridical in any extension
S(♀)"; and conversely, over a denumerable situation. -/
theorem not_forceable_iff [Countable M] {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n)
    (xs : Fin n → PName ℙ) :
    (¬ ∃ p, Forces ℙ p φ (fun i => (xs i).val)) ↔
      ∀ (G : Set M) (hG : IsGenericFilter ℙ G),
        ¬ φ.Realize Empty.elim (fun i => mkExt ℙ hG (xs i)) := by
  constructor
  · intro h G hG hφ
    obtain ⟨p, -, hp⟩ := (truth_lemma ℙ hG φ xs).1 hφ
    exact h ⟨p, hp⟩
  · rintro h ⟨p, hp⟩
    obtain ⟨G, hpG, hG⟩ := exists_generic_filter ℙ (forces_mem_P ℙ hp)
    exact h G hG ((truth_lemma ℙ hG φ xs).2 ⟨p, hpG, hp⟩)

/-- **The third case, corrected**: a formula is forceable without being forced
by `∅` exactly when it is veridical in some generic extensions and erroneous in
others. This is the "aleatory field" of p. 414. -/
theorem forceable_not_forced_iff [Countable M] {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n)
    (xs : Fin n → PName ℙ) :
    ((∃ p, Forces ℙ p φ (fun i => (xs i).val)) ∧ ¬ Forces ℙ ℙ.one φ (fun i => (xs i).val)) ↔
      (∃ (G : Set M) (hG : IsGenericFilter ℙ G),
          φ.Realize Empty.elim (fun i => mkExt ℙ hG (xs i))) ∧
        ∃ (G : Set M) (hG : IsGenericFilter ℙ G),
          ¬ φ.Realize Empty.elim (fun i => mkExt ℙ hG (xs i)) := by
  rw [forces_one_iff ℙ φ xs]
  have h2 := not_forceable_iff ℙ φ xs
  constructor
  · rintro ⟨hf, hn⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      push Not at h
      exact (h2.2 fun G hG => h G hG) hf
    · by_contra h
      push Not at h
      exact hn h
  · rintro ⟨⟨G, hG, hφ⟩, ⟨G', hG', hφ'⟩⟩
    refine ⟨?_, fun h => hφ' (h G' hG')⟩
    by_contra h
    exact h2.1 h G hG hφ

/-! #### The printed third case fails -/

/-- Badiou's principle d (p. 364), "the principle of choice": every condition
is dominated by two incompatible conditions. -/
def ChoicePrincipleM : Prop :=
  ∀ p : M, p ∈ₘ ℙ.P → ∃ q r : M, ple ℙ q p ∧ ple ℙ r p ∧ ¬ compat ℙ q r

theorem not_compat_of_le {p q r : M} (h : ¬ compat ℙ p q) (hr : ple ℙ r q) : ¬ compat ℙ p r :=
  fun ⟨s, hs, hsp, hsr⟩ => h ⟨s, hs, hsp, ple_trans ℙ hsr hr⟩

/-- Under principle d there are three pairwise incompatible conditions. -/
theorem exists_three_incompatible (hP : ChoicePrincipleM ℙ) :
    ∃ p₁ p₂ r : M, p₁ ∈ₘ ℙ.P ∧ p₂ ∈ₘ ℙ.P ∧ r ∈ₘ ℙ.P ∧
      ¬ compat ℙ p₁ p₂ ∧ ¬ compat ℙ p₁ r ∧ ¬ compat ℙ p₂ r := by
  obtain ⟨q₁, q₂, h₁, h₂, h₁₂⟩ := hP ℙ.one ℙ.one_mem
  obtain ⟨s₁, s₂, hs₁, hs₂, hs₁₂⟩ := hP q₂ (ple_mem_left ℙ h₂)
  refine ⟨s₁, s₂, q₁, ple_mem_left ℙ hs₁, ple_mem_left ℙ hs₂, ple_mem_left ℙ h₁, hs₁₂, ?_, ?_⟩
  · exact fun h => not_compat_of_le ℙ h₁₂ hs₁ (compat_symm ℙ h)
  · exact fun h => not_compat_of_le ℙ h₁₂ hs₂ (compat_symm ℙ h)

/-- The canonical name of a condition is in the name of the generic part
exactly when the condition is in the generic part. -/
theorem embedG_mem_Gdot_iff {G : Set M} (hG : IsGenericFilter ℙ G) (p : M) :
    embedG ℙ hG p ∈ₘ mkExt ℙ hG ⟨Gdot ℙ, isPName_Gdot ℙ⟩ ↔ p ∈ G := by
  rw [mem_Gdot_iff]
  constructor
  · rintro ⟨q, hq, he⟩
    rwa [(embedG_inj ℙ hG).1 he]
  · exact fun h => ⟨p, h, rfl⟩

/-- The statement "`π₁ ∈ ♀` or `π₂ ∈ ♀`", on the names `μ(π₁)`, `μ(π₂)`, `♀̇`. -/
def eitherFormula : L_ZFC.BoundedFormula Empty 3 := memF 0 2 ⊔ memF 1 2

/-- The names `μ(π₁)`, `μ(π₂)` and `♀̇`. -/
noncomputable def eitherNames (p₁ p₂ : M) : Fin 3 → PName ℙ :=
  ![⟨checkM ℙ p₁, isPName_checkM ℙ p₁⟩, ⟨checkM ℙ p₂, isPName_checkM ℙ p₂⟩,
    ⟨Gdot ℙ, isPName_Gdot ℙ⟩]

theorem realize_either {G : Set M} (hG : IsGenericFilter ℙ G) (p₁ p₂ : M) :
    eitherFormula.Realize Empty.elim (fun i => mkExt ℙ hG (eitherNames ℙ p₁ p₂ i)) ↔
      p₁ ∈ G ∨ p₂ ∈ G := by
  simp only [eitherFormula, BoundedFormula.realize_sup, realize_memF]
  exact or_congr (embedG_mem_Gdot_iff ℙ hG p₁) (embedG_mem_Gdot_iff ℙ hG p₂)

/-- **The third case of p. 416 is wrong as printed**: "the formula λ, forced by a
condition π, is veridical in certain extensions S(♀), those in which π ∈ ♀, and
not in others" (also p. 414: "erroneous in others (when ¬(π₁ ∈ ♀))"). Over any
denumerable situation whose conditions obey principle d, the statement
"`π₁ ∈ ♀` or `π₂ ∈ ♀`" (`π₁`, `π₂` incompatible) is forced by `π₁`, is not
forced by `∅` (so it falls under the third case), and is veridical in an
extension whose generic part does not contain `π₁`. -/
theorem printed_case_three_fails [Countable M] (hP : ChoicePrincipleM ℙ) :
    ∃ (φ : L_ZFC.BoundedFormula Empty 3) (xs : Fin 3 → PName ℙ) (p : M),
      Forces ℙ p φ (fun i => (xs i).val) ∧ ¬ Forces ℙ ℙ.one φ (fun i => (xs i).val) ∧
      ∃ (G : Set M) (hG : IsGenericFilter ℙ G), p ∉ G ∧
        φ.Realize Empty.elim (fun i => mkExt ℙ hG (xs i)) := by
  obtain ⟨p₁, p₂, r, hp₁, hp₂, hr, h₁₂, h₁r, h₂r⟩ := exists_three_incompatible ℙ hP
  -- two members of a generic filter are compatible
  have hcomp : ∀ {G : Set M}, IsGenericFilter ℙ G → ∀ {a b : M}, a ∈ G → b ∈ G → compat ℙ a b :=
    fun hG _ _ ha hb =>
      let ⟨c, hc, hca, hcb⟩ := hG.compat ha hb; ⟨c, hG.sub_P c hc, hca, hcb⟩
  refine ⟨eitherFormula, eitherNames ℙ p₁ p₂, p₁, ?_, ?_, ?_⟩
  · exact (forces_iff_forall_generic ℙ hp₁ _ _).2 fun G hG hG₁ =>
      (realize_either ℙ hG p₁ p₂).2 (Or.inl hG₁)
  · intro h
    obtain ⟨G, hrG, hG⟩ := exists_generic_filter ℙ hr
    rcases (realize_either ℙ hG p₁ p₂).1 ((forces_one_iff ℙ _ _).1 h G hG) with h₁ | h₂
    · exact h₁r (hcomp hG h₁ hrG)
    · exact h₂r (hcomp hG h₂ hrG)
  · obtain ⟨G, hp₂G, hG⟩ := exists_generic_filter ℙ hp₂
    exact ⟨G, hG, fun h₁ => h₁₂ (hcomp hG h₁ hp₂G),
      (realize_either ℙ hG p₁ p₂).2 (Or.inr hp₂G)⟩

/-! ### Meditation 35, §5a: deciding the undecidable -/

/-- **A generic truth decides every statement** (against the third outcome of
p. 407, "it will have remained undecidable ... nothing forces it in the truth
which results from such a procedure"): some condition of `♀` forces the
statement or its negation. -/
theorem generic_decides {G : Set M} (hG : IsGenericFilter ℙ G) {n : ℕ}
    (φ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → PName ℙ) :
    ∃ p ∈ G, Forces ℙ p φ (fun i => (xs i).val) ∨ Forces ℙ p (∼φ) (fun i => (xs i).val) := by
  by_cases h : φ.Realize Empty.elim (fun i => mkExt ℙ hG (xs i))
  · obtain ⟨p, hp, hf⟩ := (truth_lemma ℙ hG φ xs).1 h
    exact ⟨p, hp, Or.inl hf⟩
  · obtain ⟨p, hp, hf⟩ := (truth_lemma ℙ hG (∼φ) xs).1 (BoundedFormula.realize_not.2 h)
    exact ⟨p, hp, Or.inr hf⟩

/-- The conditions that decide a statement form a domination: every condition
is dominated by one that forces the statement or its negation. -/
theorem decide_dense {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → M) {q : M}
    (hq : q ∈ₘ ℙ.P) : ∃ r, ple ℙ r q ∧ (Forces ℙ r φ xs ∨ Forces ℙ r (∼φ) xs) := by
  by_cases h : Forces ℙ q (∼φ) xs
  · exact ⟨q, ple_refl ℙ hq, Or.inr h⟩
  · rw [forces_not_iff] at h
    push Not at h
    obtain ⟨r, hrq, hr⟩ := h hq
    exact ⟨r, hrq, Or.inl hr⟩

/-- "Suppose that a statement of the subject-language is such that certain terms
force it and others force its negation. What can be known is that this
statement is undecidable" (p. 406): for a sentence, both it and its negation
are consistent with ZFC. -/
theorem undecidable_of_forced_both [Countable M] {φ : L_ZFC.Sentence} {p q : M}
    (hp : Forces ℙ p φ Fin.elim0) (hq : Forces ℙ q (∼φ) Fin.elim0) :
    Consistent (insert φ ZFC) ∧ Consistent (insert (∼φ) ZFC) := by
  have key : ∀ {ψ : L_ZFC.Sentence} {r : M}, Forces ℙ r ψ Fin.elim0 →
      Consistent (insert ψ ZFC) := by
    intro ψ r hr
    obtain ⟨G, hrG, hG⟩ := exists_generic_filter ℙ (forces_mem_P ℙ hr)
    have : ForcingExt ℙ hG ⊨ ZFC := forcingExt_models_ZFC ℙ hG
    have : ForcingExt ℙ hG ⊨ insert ψ ZFC := by
      rw [Theory.model_iff]
      rintro χ (rfl | hχ)
      · exact (truth_lemma_sentence ℙ hG _).2 ⟨r, hrG, hr⟩
      · exact Theory.realize_sentence_of_mem ZFC hχ
    exact consistent_of_model _ (ForcingExt ℙ hG)
  exact ⟨key hp, key hq⟩

/-! ### Meditation 36, §3: theorem or undecidable (pp. 418–419) -/

/-- "If a statement A is veridical in S(♀), set theory ... supplemented by the
formula A is consistent" (p. 418). -/
theorem consistent_of_veridical {G : Set M} (hG : IsGenericFilter ℙ G) {φ : L_ZFC.Sentence}
    (h : ForcingExt ℙ hG ⊨ φ) : Consistent (insert φ ZFC) := by
  have : ForcingExt ℙ hG ⊨ ZFC := forcingExt_models_ZFC ℙ hG
  have : ForcingExt ℙ hG ⊨ insert φ ZFC := by
    rw [Theory.model_iff]
    rintro χ (rfl | hχ)
    · exact h
    · exact Theory.realize_sentence_of_mem ZFC hχ
  exact consistent_of_model _ (ForcingExt ℙ hG)

/-- "A veridical statement A in a generic extension S(♀) is either a theorem of
ontology or a statement undecidable by ontology" (p. 419). Theorems are taken
semantically (`ZFC ⊨ᵇ φ`), which Gödel's completeness theorem identifies with
derivability. -/
theorem theorem_or_undecidable {G : Set M} (hG : IsGenericFilter ℙ G) {φ : L_ZFC.Sentence}
    (h : ForcingExt ℙ hG ⊨ φ) :
    ZFC ⊨ᵇ φ ∨ (Consistent (insert φ ZFC) ∧ Consistent (insert (∼φ) ZFC)) := by
  by_cases hT : ZFC ⊨ᵇ φ
  · exact Or.inl hT
  · rw [models_iff_not_consistent, not_not] at hT
    exact Or.inr ⟨consistent_of_veridical ℙ hG h, hT⟩

/-- **"The axioms are all forced by ∅"** (p. 416), over a denumerable situation. -/
theorem axioms_forced_by_one [Countable M] {φ : L_ZFC.Sentence} (hφ : φ ∈ ZFC) :
    Forces ℙ ℙ.one φ Fin.elim0 :=
  (forces_sentence_iff ℙ ℙ.one_mem φ).2 fun _ hG _ =>
    have : ForcingExt ℙ hG ⊨ ZFC := forcingExt_models_ZFC ℙ hG
    Theory.realize_sentence_of_mem ZFC hφ

/-- "A generic extension of a quasi-complete situation is also itself
quasi-complete" (Section 2, p. 416; Appendix 8). -/
theorem generic_extension_models_ZFC {G : Set M} (hG : IsGenericFilter ℙ G) :
    ForcingExt ℙ hG ⊨ ZFC :=
  forcingExt_models_ZFC ℙ hG

/-- "If S is denumerable so is S(♀)" (Appendix 8, p. 467). -/
theorem generic_extension_countable [Countable M] {G : Set M} (hG : IsGenericFilter ℙ G) :
    Countable (ForcingExt ℙ hG) :=
  inferInstance

/-! ### Meditation 35, §5b–c: nothing disappears; the principle of inexistents -/

/-- "All the multiples of the fundamental situation are also presented in the
new situation. They cannot disappear" (p. 407): the canonical names embed `S`
into `S(♀)`, preserving and reflecting belonging. -/
theorem nothing_disappears {G : Set M} (hG : IsGenericFilter ℙ G) :
    Function.Injective (embedG ℙ hG) ∧ ∀ x y : M, embedG ℙ hG x ∈ₘ embedG ℙ hG y ↔ x ∈ₘ y :=
  ⟨fun _ _ h => (embedG_inj ℙ hG).1 h, fun _ _ => embedG_mem_iff ℙ hG⟩

/-- **The principle of inexistents** (p. 409), ontological instance: "if a
presentation's qualification in the new situation is linked to an
inexistence, then this presentation was already qualified thus in the ancient
situation". Being a cardinal is such a qualification (no one-to-one
correspondence with a smaller ordinal exists), and a multiple of `S` that is a
cardinal in `S(♀)` is a cardinal in `S`. -/
theorem principle_of_inexistents {G : Set M} (hG : IsGenericFilter ℙ G) {κ : M}
    (hκ : IsCardinalM (embedG ℙ hG κ)) : IsCardinalM κ :=
  embedG_isCardinalM_down ℙ hG hκ

/-- **Every cardinal of `S(♀)` was already a cardinal of `S`**: the principle of
inexistents (`principle_of_inexistents`) together with the fact that the
extension has no new ordinal (`BeingAndEvent.Subject.exists_ordinal_embed`,
Meditation 34 §6). -/
theorem cardinals_of_extension {G : Set M} (hG : IsGenericFilter ℙ G) (x : ForcingExt ℙ hG)
    (hx : IsCardinalM x) : ∃ κ : M, IsCardinalM κ ∧ x = embedG ℙ hG κ := by
  obtain ⟨β, -, rfl⟩ := exists_ordinal_embed hG x hx.1
  exact ⟨β, embedG_isCardinalM_down ℙ hG hx, rfl⟩

/-- Ordinals of `S` remain ordinals in `S(♀)`, and conversely for the multiples
of `S`. (That *every* ordinal of `S(♀)` comes from `S` is `ordinals_exactly`, in
`BeingAndEvent/Ordinals.lean`.) -/
theorem ordinals_persist {G : Set M} (hG : IsGenericFilter ℙ G) {α : M} :
    IsOrdinalM (embedG ℙ hG α) ↔ IsOrdinalM α :=
  embedG_isOrdinalM ℙ hG

/-- `ω₀` "is an absolute term" (p. 420): the canonical name of `ω₀` of `S` refers
to `ω₀` of `S(♀)`. -/
theorem omega_absolute {G : Set M} (hG : IsGenericFilter ℙ G) :
    embedG ℙ hG (omegaM M) = omegaM (ForcingExt ℙ hG) :=
  embedG_omegaM ℙ hG

/-! ### Appendix 11, inside the extension -/

/-- **The incompatibility Badiou does prove** (p. 475): if `π₁` forces that `f` is
a function from `α` to `δ`, conditions below `π₁` forcing `f(β) = γ₁` and
`f(β) = γ₂` with `γ₁ ≠ γ₂` (the same `β`) are incompatible. -/
theorem same_argument_incompatible [Countable M] {p₀ q₁ q₂ fdot A B a b₁ b₂ : M}
    (hfdot : IsPName ℙ fdot)
    (hp₀ : Forces ℙ p₀ funcFormula ![fdot, checkM ℙ A, checkM ℙ B])
    (hq₁ : ple ℙ q₁ p₀) (hq₂ : ple ℙ q₂ p₀)
    (hf₁ : Forces ℙ q₁ appCheckFormula ![fdot, checkM ℙ a, checkM ℙ b₁])
    (hf₂ : Forces ℙ q₂ appCheckFormula ![fdot, checkM ℙ a, checkM ℙ b₂])
    (hne : b₁ ≠ b₂) : ¬ compat ℙ q₁ q₂ :=
  forces_appCheck_incompat ℙ hfdot hp₀ hq₁ hq₂ hf₁ hf₂ hne

/-- **Antichain criterion** (pp. 425–426, Appendix 11), internal version: if
every antichain of `S` has fewer than `κ` elements in `S` (`κ` regular), the
cardinals of `S` from `κ` on are maintained in `S(♀)`. -/
theorem maintained_of_antichains [Countable M] {G : Set M} (hG : IsGenericFilter ℙ G)
    {κ lam : M} (hcc : IsKappaCCM ℙ κ) (hκ : IsRegularCardM κ) (hlam : IsCardinalM lam)
    (hle : κ ⊆ₘ lam) : IsCardinalM (embedG ℙ hG lam) :=
  kappaCC_preserves_cardinals_ge ℙ hG hcc hκ hlam hle

end Law

/-! ### Cohen's theorem and the independence of the continuum hypothesis -/

section Cohen

open ZFCForcing.Cohen ZFCForcing.Constructible

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- **Appendix 12 inside `S`**: Cohen's conditions (finite partial functions
`ω₂ × ω₀ → 2` of `S`) have no antichain of cardinality `ω₁` in `S`. -/
theorem cohen_ccc : IsKappaCCM (cohenPoset M) (succCardM (omegaM M)) :=
  cohenPoset_ccc

/-- **"With such a set of conditions, the cardinals are all maintained"**
(p. 426): every cardinal of `S` from `ω₁` on is still a cardinal in `S(♀)`. -/
theorem cohen_maintains_cardinals [Countable M] {G : Set M}
    (hG : IsGenericFilter (cohenPoset M) G) {lam : M} (hlam : IsCardinalM lam)
    (hle : succCardM (omegaM M) ⊆ₘ lam) : IsCardinalM (embedG (cohenPoset M) hG lam) :=
  kappaCC_preserves_cardinals_ge (cohenPoset M) hG cohenPoset_ccc
    (succCardM_isRegular ⟨omegaM_isCardinal (M := M), subM_refl _⟩) hlam hle

/-- **Errancy of excess** (Section 4 and 6, pp. 420–427), for `δ = ω₂`: in a
Cohen generic extension of a denumerable situation, the continuum hypothesis
is erroneous. -/
theorem errancy_of_excess [Countable M] {G : Set M} (hG : IsGenericFilter (cohenPoset M) G) :
    ForcingExt (cohenPoset M) hG ⊨ ∼CH_sentence :=
  cohen_models_not_CH hG

/-- **"With such a set of conditions, the cardinals are all maintained"**
(p. 426), for conditions over any `δ`: every cardinal of `S` from `ω₁` on is
still a cardinal in `S(♀)`. -/
theorem cohenAt_maintains_cardinals [Countable M] {δ : M} {G : Set M}
    (hG : IsGenericFilter (cohenPosetAt δ) G) {lam : M} (hlam : IsCardinalM lam)
    (hle : succCardM (omegaM M) ⊆ₘ lam) : IsCardinalM (embedG (cohenPosetAt δ) hG lam) :=
  kappaCC_preserves_cardinals_ge (cohenPosetAt δ) hG (cohenPosetAt_ccc δ)
    (succCardM_isRegular ⟨omegaM_isCardinal (M := M), subM_refl _⟩) hlam hle

/-- **The excess of the state can be made to surpass any cardinal of `S`**
(Meditation 36, pp. 419–428). For every cardinal `δ` of a denumerable situation
`S` with `ω₁ < δ`, there is a generic part for Cohen's conditions over `δ` such
that, in `S(♀)`, `δ` is still a cardinal, the set of parts of `ω₀` has at least
`δ` elements, and the continuum hypothesis is erroneous. This is Badiou's "sets
of conditions exist which force, in a generic extension, the set of parts of ω₀
to surpass any given cardinal of that extension" (p. 428). -/
theorem errancy_of_excess_any [Countable M] {δ : M} (hδ : IsCardinalM δ)
    (hω₁δ : succCardM (omegaM M) ∈ₘ δ) :
    ∃ (G : Set M) (hG : IsGenericFilter (cohenPosetAt δ) G),
      IsCardinalM (embedG (cohenPosetAt δ) hG δ) ∧
      CardLeM (embedG (cohenPosetAt δ) hG δ)
        (powersetM (omegaM (ForcingExt (cohenPosetAt δ) hG))) ∧
      ForcingExt (cohenPosetAt δ) hG ⊨ ∼CH_sentence := by
  obtain ⟨G, -, hG⟩ := exists_generic_filter (cohenPosetAt δ) (cohenPosetAt δ).one_mem
  exact ⟨G, hG, cohenAt_models_not_CH hδ hω₁δ hG⟩

/-- **"Surpass", strictly**: for every cardinal `δ ≥ ω₁` of a denumerable
situation `S` there is a generic extension (Cohen's conditions over the next
cardinal) in which `δ` is still a cardinal and the set of parts of `ω₀` has
*more* than `δ` elements (p. 428). -/
theorem errancy_of_excess_surpass [Countable M] {δ : M} (hδ : IsCardinalM δ)
    (hω₁δ : succCardM (omegaM M) ⊆ₘ δ) :
    ∃ (G : Set M) (hG : IsGenericFilter (cohenPosetAt (succCardM δ)) G),
      IsCardinalM (embedG (cohenPosetAt (succCardM δ)) hG δ) ∧
      ¬ CardLeM (powersetM (omegaM (ForcingExt (cohenPosetAt (succCardM δ)) hG)))
          (embedG (cohenPosetAt (succCardM δ)) hG δ) := by
  have hspec := succCardM_spec hδ
  have hδmem : δ ∈ₘ succCardM δ := hspec.2.2.1
  have hω₁mem : succCardM (omegaM M) ∈ₘ succCardM δ := by
    rcases (ord_sub_iff (succCardM_spec (omegaM_isCardinal (M := M))).1.1 hδ.1).mp hω₁δ with h | h
    · exact ord_mem_trans hspec.1.1 h hδmem
    · rw [h]; exact hδmem
  obtain ⟨G, hG, hcard, hle, -⟩ := errancy_of_excess_any hspec.1 hω₁mem
  refine ⟨G, hG, cohenAt_maintains_cardinals hG hδ hω₁δ, fun h => ?_⟩
  exact not_cardLeM_of_ord_lt hcard ((embedG_mem_iff _ hG).mpr hδmem) (cardLeM_trans hle h)

/-- In any situation (model of ZFC) some cardinal has no one-to-one map into the set of parts of
`ω₀`: the set of parts of `ω₀` has a cardinality `c`, and the next cardinal `c⁺` does not
inject into it. -/
theorem exists_cardinal_not_le_parts {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] :
    ∃ κ : N, IsCardinalM κ ∧ ¬ CardLeM κ (powersetM (omegaM N)) := by
  have hc := cardM_isCardinal (powersetM (omegaM N))
  have hs := succCardM_spec hc
  refine ⟨succCardM (cardM (powersetM (omegaM N))), hs.1, fun h => ?_⟩
  exact not_cardLeM_of_ord_lt hs.1 hs.2.2.1
    (cardLeM_trans h (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))))

/-- **The literal reading of "any given cardinal of that extension" is false** (p. 428, item k).
No generic extension has its set of parts of `ω₀` surpassing *all* of its own cardinals; the
quantifiers must run as in `errancy_of_excess_any`: for each cardinal of `S`, some extension.
The set of parts of `ω₀` always has a cardinality, and the next cardinal is out of its reach. -/
theorem no_extension_surpasses_every_cardinal {ℙ : ForcingPoset M} {G : Set M}
    (hG : IsGenericFilter ℙ G) :
    ∃ κ : ForcingExt ℙ hG, IsCardinalM κ ∧
      ¬ CardLeM κ (powersetM (omegaM (ForcingExt ℙ hG))) :=
  exists_cardinal_not_le_parts

end Cohen

/-- **Meditation 35, §5a, refuted for veracity in `S`**: "it is not possible to
modify the established veracity of a statement by adding to a situation a truth
of that situation" (p. 406). There is a denumerable quasi-complete situation
(the constructible universe of a countable model) in which the continuum
hypothesis is veridical, and a generic extension of it in which it is
erroneous. -/
theorem veracity_modified :
    ∃ (N : Type) (_ : L_ZFC.Structure N) (_ : N ⊨ ZFC), Countable N ∧ N ⊨ CH_sentence ∧
      ∃ (G : Set N) (hG : IsGenericFilter (Cohen.cohenPoset N) G),
        ForcingExt (Cohen.cohenPoset N) hG ⊨ ∼CH_sentence := by
  obtain ⟨M, _, _, _, hM⟩ := exists_countable_ZFC_model
  have hL : Constructible.LModel M ⊨ ZFC := Constructible.LModel_models_ZFC
  obtain ⟨G, -, hG⟩ := exists_generic_filter (Cohen.cohenPoset (Constructible.LModel M))
    (Cohen.cohenPoset (Constructible.LModel M)).one_mem
  exact ⟨Constructible.LModel M, inferInstance, hL, inferInstance,
    Constructible.LModel_models_CH, G, hG, Cohen.cohen_models_not_CH hG⟩

/-- **The independence of the continuum hypothesis** (p. 419, Meditations 29
and 36): neither `CH` nor its negation is a theorem of ZFC. (`ZFC_consistent`
holds in Lean, whose type theory is stronger than ZFC.) -/
theorem CH_independent : ¬ (ZFC ⊨ᵇ CH_sentence) ∧ ¬ (ZFC ⊨ᵇ ∼CH_sentence) := by
  refine ⟨fun h => (models_iff_not_consistent _ _).1 h (Cohen.not_CH_consistent ZFC_consistent), ?_⟩
  intro h
  refine (models_iff_not_consistent _ _).1 h ?_
  obtain ⟨N⟩ := Constructible.CH_consistent ZFC_consistent
  have hN : N ⊨ insert (∼∼CH_sentence) ZFC := by
    rw [Theory.model_iff]
    rintro χ (rfl | hχ)
    · simp only [Sentence.realize_not, not_not]
      exact Theory.realize_sentence_of_mem (insert CH_sentence ZFC) (Set.mem_insert _ _)
    · exact Theory.realize_sentence_of_mem (insert CH_sentence ZFC) (Set.mem_insert_of_mem _ hχ)
  exact consistent_of_model _ N

end Subject
end BeingAndEvent
