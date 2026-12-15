import BeingAndEvent.Subject
import LogicsOfWorlds.BookI.Semantics
import LogicsOfWorlds.BookVI.Points
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# The political trace: `ε ⇒ {St(A) = α}` (LoW pp. 69–72), read with forcing

Book I's typology gives the trace of a *political* truth as the fixing of an
errant measure:

> "if the world we start from is indeed the gap between simple exposition or
> presentation (let's say a multiple `A`) and a statist representation (let's say
> `St(A)`), whose superpower with regard to `A` is measureless, and if the event
> has as its trace a fixed measure of this superpower, say: `(Pow(St(A)) = α)`
> then every body referred to `ε` is the bearer of a political subjective
> formalism" (p. 70);
>
> "The superpower of `St(A)` is errant. The event fixes it: `ε ⇒ {St(A) = α}`"
> (p. 72).

The mathematics behind "errant" is the excess of the state over the situation
and Cohen's theorem (*Being and Event*, Meditation 36), formalized in
`BeingAndEvent/Subject.lean`. The formula `ε ⇒ …` is written with the `⇒` of
the Greater Logic, the dependence `p ⇒ q = M ↔ p ≤ q` (Book V, p. 392). This file
reads the two together.

## The world of conditions

The conditions `ℙ` of a forcing poset over a model `M` of ZFC form a preorder
(`q ≤ p` when `q` says more). Its lower sets form a complete Heyting algebra, so
a *transcendental*: the **world of conditions** `LowerSet (Cond ℙ)`. The truth
value of a formula `φ` is the set of conditions that force it (`value`). The
library's forcing relation is Kripke–Joyal forcing, so `value` respects the
Greater Logic's connectives on the nose:

* `value_imp`: `value (φ ⟹ ψ) = value φ ⇨ value ψ` (dependence);
* `value_falsum`, `value_not`: `value ⊥ = µ`, `value ∼φ = (value φ)ᶜ` (the reverse);
* `value_eq_top_iff`: `value φ = M` exactly when `∅` (the empty condition, `ℙ.one`)
  forces `φ`, i.e. when `φ` is veridical in every generic extension.

## Results

1. **LoW's `⇒` is Badiou's forcing** (`trace_imp_eq_top_iff`). Taking the trace as a
   condition `ε`, with `Eε = ↓ε`, the formula `ε ⇒ φ` is maximally true exactly when
   `ε` forces `φ`. After the event (a generic part containing `ε`), `φ` is veridical
   in the extension (`veridical_of_trace`).
2. **Points are filters, truths are generic points.** Every filter of conditions is a
   point of the world (`filterPoint`; Book VI, p. 438). The generic one decides each
   sentence as the extension does (`filterPoint_value`, the truth lemma): the event
   passes from the world of conditions to a point of it.
3. **Errancy** (`errant_iff`): a sentence has a value strictly between `µ` and `M`
   exactly when some condition forces it and some condition forces its negation. This
   is the "aleatory" third case of p. 414 (`Subject.forceable_not_forced_iff`).
4. **Cohen's conditions fix the measure from the empty trace** (`cohen_value_not_CH`,
   `cohenAt_value_not_CH`, `cohen_value_CH`): in the world of Cohen's conditions the
   statement "the state of `ω₀` is bigger than `ℵ₁`" has value `M`, and its negation
   has value `µ`. Every trace, even `∅`, implies it (`cohen_trace_fixes_measure`). So
   the generic truth does not fix the measure, the **site** does. Errancy is between
   sites over the same situation (`sites_differ`).
5. **Errant is not unconstrained** (`measure_cofinality`, `measure_ne_aleph_omega`):
   the measure of the state of an infinite presentation exceeds the presentation
   (Cantor) and has cofinality above it (König), so it can never be `ℵ_ω` for a
   countable `A`. And for a finite presentation it is the finite number `2ⁿ`
   (`finite_measure`): there is nothing to fix.
6. **Across an event** (`trace_imp_before`, `trace_imp_after`): with Book V's trace
   (`Eε = µ` before, `Eε = M` after), `ε ⇒ X` is vacuously `M` before the event, and
   after it is worth exactly `X`: the political trace adds nothing to the measure
   statement beyond its truth after the event.
-/

open FirstOrder FirstOrder.Language
open ZFCForcing ZFCForcing.L_ZFC ZFCForcing.Model ZFCForcing.Forcing
open BeingAndEvent.Subject

namespace LogicsOfWorlds

namespace BookI

namespace PoliticalTrace

/-! ## Heyting implication in a frame of lower sets (Kripke–Joyal) -/

section Heyting

variable {α : Type*} [Preorder α]

/-- In the frame of lower sets, `p` lies in `U ⇨ V` exactly when every extension of `p`
that lies in `U` lies in `V`. -/
theorem mem_himp_iff {U V : LowerSet α} {p : α} :
    p ∈ U ⇨ V ↔ ∀ q ≤ p, q ∈ U → q ∈ V := by
  rw [← LowerSet.Iic_le, le_himp_iff]
  constructor
  · intro h q hq hqU
    exact h ⟨hq, hqU⟩
  · intro h q hq
    exact h q hq.1 hq.2

/-- `p` lies in the reverse `Uᶜ` exactly when no extension of `p` lies in `U`. -/
theorem mem_compl_iff {U : LowerSet α} {p : α} : p ∈ Uᶜ ↔ ∀ q ≤ p, q ∉ U := by
  rw [← himp_bot, mem_himp_iff]
  simp

/-- `ε ⇒ U` is maximal exactly when `ε` lies in `U`. -/
theorem himp_Iic_eq_top_iff {U : LowerSet α} {ε : α} : (LowerSet.Iic ε ⇨ U) = ⊤ ↔ ε ∈ U := by
  rw [himp_eq_top_iff, LowerSet.Iic_le]

end Heyting

/-! ## The world of conditions -/

section World

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] (ℙ : ForcingPoset M)

/-- The conditions of a forcing poset, as a preorder: `q ≤ p` when `q` extends `p`
(Badiou: `π₂` "dominates" `π₁`, `π₁ ⊂ π₂`). -/
def Cond : Type _ := {p : M // p ∈ₘ ℙ.P}

instance : Preorder (Cond ℙ) where
  le q p := ple ℙ q.val p.val
  le_refl p := ple_refl ℙ p.property
  le_trans _ _ _ h₁ h₂ := ple_trans ℙ h₁ h₂

/-- The truth value of a formula, with parameters, in the world of conditions: the set of
conditions that force it. -/
def value {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → M) : LowerSet (Cond ℙ) where
  carrier := {p | Forces ℙ p.val φ xs}
  lower' := fun _ _ hba ha => forces_le ℙ hba ha

variable {ℙ}

@[simp] theorem mem_value {n : ℕ} {φ : L_ZFC.BoundedFormula Empty n} {xs : Fin n → M}
    {p : Cond ℙ} : p ∈ value ℙ φ xs ↔ Forces ℙ p.val φ xs := Iff.rfl

/-- **Forcing implication is dependence.** -/
theorem value_imp {n : ℕ} (φ ψ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → M) :
    value ℙ (φ.imp ψ) xs = value ℙ φ xs ⇨ value ℙ ψ xs := by
  refine SetLike.ext fun p => ?_
  rw [mem_himp_iff]
  exact ⟨fun h q hq hφ => h.2 q.val hq hφ,
    fun h => ⟨p.property, fun q hq hφ => h ⟨q, ple_mem_left ℙ hq⟩ hq hφ⟩⟩

/-- The absurd has the minimal value `µ`. -/
theorem value_falsum {n : ℕ} (xs : Fin n → M) :
    value ℙ (⊥ : L_ZFC.BoundedFormula Empty n) xs = ⊥ := by
  refine SetLike.ext fun p => ?_
  exact ⟨fun h => h.elim, fun h => h.elim⟩

/-- **Forcing negation is the reverse** (Badiou p. 415: "no condition dominating `π`
forces `A`"). -/
theorem value_not {n : ℕ} (φ : L_ZFC.BoundedFormula Empty n) (xs : Fin n → M) :
    value ℙ (∼φ) xs = (value ℙ φ xs)ᶜ := by
  rw [← himp_bot, ← value_falsum xs, ← value_imp]
  rfl

/-- A statement has the maximal value exactly when the empty condition forces it
(first case of p. 416). -/
theorem value_eq_top_iff {n : ℕ} {φ : L_ZFC.BoundedFormula Empty n} {xs : Fin n → M} :
    value ℙ φ xs = ⊤ ↔ Forces ℙ ℙ.one φ xs := by
  constructor
  · intro h
    have : (⟨ℙ.one, ℙ.one_mem⟩ : Cond ℙ) ∈ value ℙ φ xs := by rw [h]; exact trivial
    exact this
  · intro h
    refine SetLike.ext fun p => ?_
    exact ⟨fun _ => trivial, fun _ => forces_le ℙ (ple_one ℙ p.property) h⟩

/-! ## Points of the world of conditions: filters -/

variable (ℙ)

/-- A filter of conditions (generic or not): a nonempty set of conditions, closed under
weakening, any two of whose members have a common extension in it. -/
structure IsFilter (G : Set M) : Prop where
  sub_P : ∀ p : M, p ∈ G → p ∈ₘ ℙ.P
  nonempty : G.Nonempty
  upward : ∀ {p q : M}, p ∈ G → q ∈ₘ ℙ.P → ple ℙ p q → q ∈ G
  compat : ∀ {p q : M}, p ∈ G → q ∈ G → ∃ r : M, r ∈ G ∧ ple ℙ r p ∧ ple ℙ r q

variable {ℙ}

theorem isFilter_of_generic {G : Set M} (hG : IsGenericFilter ℙ G) : IsFilter ℙ G :=
  ⟨hG.sub_P, hG.nonempty, hG.upward, hG.compat⟩

/-- **Every filter of conditions is a point of the world of conditions** (Book VI, p. 438): a
lower set is affirmed when the filter meets it. Genericity is not needed for this; it is what
makes the point *decide* the statements of the ground situation (`filterPoint_value`). -/
def filterPoint {G : Set M} (hG : IsFilter ℙ G) : BookVI.Point (LowerSet (Cond ℙ)) where
  φ U := ∃ p : Cond ℙ, p.val ∈ G ∧ p ∈ U
  map_inf U V := by
    constructor
    · rintro ⟨p, hpG, hp⟩
      exact ⟨⟨p, hpG, (LowerSet.mem_inf_iff.1 hp).1⟩, ⟨p, hpG, (LowerSet.mem_inf_iff.1 hp).2⟩⟩
    · rintro ⟨⟨p, hpG, hpU⟩, ⟨q, hqG, hqV⟩⟩
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.compat hpG hqG
      refine ⟨⟨r, ple_mem_left ℙ hrp⟩, hrG, LowerSet.mem_inf_iff.2 ⟨?_, ?_⟩⟩
      · exact U.lower hrp hpU
      · exact V.lower hrq hqV
  map_sSup B := by
    constructor
    · rintro ⟨p, hpG, hp⟩
      obtain ⟨U, hUB, hpU⟩ := LowerSet.mem_sSup_iff.1 hp
      exact ⟨U, hUB, p, hpG, hpU⟩
    · rintro ⟨U, hUB, p, hpG, hpU⟩
      exact ⟨p, hpG, LowerSet.mem_sSup_iff.2 ⟨U, hUB, hpU⟩⟩
  surj := by
    obtain ⟨p, hp⟩ := hG.nonempty
    exact ⟨⟨⊤, ⟨p, hG.sub_P p hp⟩, hp, trivial⟩, ⟨⊥, fun ⟨_, _, h⟩ => h⟩⟩

/-! ## The event as a point, the trace as a condition -/

/-- **The generic point decides statements as the generic extension does**: the point of the
world of conditions given by the generic part `G` affirms the truth value of a sentence exactly
when the sentence is veridical in `S(♀)` (the truth lemma, Meditation 36). -/
theorem filterPoint_value {G : Set M} (hG : IsGenericFilter ℙ G) (φ : L_ZFC.Sentence) :
    (filterPoint (isFilter_of_generic hG)).φ (value ℙ φ Fin.elim0) ↔ ForcingExt ℙ hG ⊨ φ := by
  rw [truth_lemma_sentence ℙ hG φ]
  constructor
  · rintro ⟨p, hpG, hp⟩
    exact ⟨p.val, hpG, hp⟩
  · rintro ⟨p, hpG, hp⟩
    exact ⟨⟨p, hG.sub_P p hpG⟩, hpG, hp⟩

/-- A condition is affirmed by the point exactly when it belongs to the filter: the trace `ε`
of LoW (`Eε = M` after the event) is a condition of the generic part. -/
theorem filterPoint_Iic {G : Set M} (hG : IsFilter ℙ G) (ε : Cond ℙ) :
    (filterPoint hG).φ (LowerSet.Iic ε) ↔ ε.val ∈ G := by
  constructor
  · rintro ⟨p, hpG, hp⟩
    exact hG.upward hpG ε.property hp
  · intro h
    exact ⟨ε, h, LowerSet.mem_Iic_iff.2 le_rfl⟩

/-- **LoW's `⇒` is Badiou's forcing.** In the world of conditions, `ε ⇒ φ` is maximally true
exactly when the condition `ε` forces `φ`. -/
theorem trace_imp_eq_top_iff {n : ℕ} {φ : L_ZFC.BoundedFormula Empty n} {xs : Fin n → M}
    {ε : Cond ℙ} :
    (LowerSet.Iic ε ⇨ value ℙ φ xs) = ⊤ ↔ Forces ℙ ε.val φ xs :=
  himp_Iic_eq_top_iff

/-- **After the event the trace has its consequence.** If the trace `ε` is a condition of the
generic part and `ε ⇒ φ` is maximally true, the sentence `φ` is veridical in the generic
extension. -/
theorem veridical_of_trace {ε : Cond ℙ} {φ : L_ZFC.Sentence}
    (h : (LowerSet.Iic ε ⇨ value ℙ φ Fin.elim0) = ⊤) {G : Set M} (hG : IsGenericFilter ℙ G)
    (hε : ε.val ∈ G) : ForcingExt ℙ hG ⊨ φ :=
  (truth_lemma_sentence ℙ hG φ).2 ⟨ε.val, hε, trace_imp_eq_top_iff.1 h⟩

/-- **Errancy.** A sentence has a value strictly between `µ` and `M` in the world of
conditions exactly when some condition forces it and some condition forces its negation:
Badiou's "aleatory" third case (p. 414, corrected as `Subject.forceable_not_forced_iff`). -/
theorem errant_iff (φ : L_ZFC.Sentence) :
    (value ℙ φ Fin.elim0 ≠ ⊥ ∧ value ℙ φ Fin.elim0 ≠ ⊤) ↔
      (∃ ε : Cond ℙ, Forces ℙ ε.val φ Fin.elim0) ∧
        ∃ ε : Cond ℙ, Forces ℙ ε.val (∼φ) Fin.elim0 := by
  constructor
  · rintro ⟨hbot, htop⟩
    refine ⟨?_, ?_⟩
    · by_contra hno
      push Not at hno
      exact hbot (bot_unique fun p hp => hno p hp)
    · by_contra hno
      push Not at hno
      apply htop
      rw [value_eq_top_iff]
      refine forces_dense ℙ ℙ.one_mem (fun i => i.elim0) fun q hq => ?_
      by_contra hr
      push Not at hr
      exact hno ⟨q, ple_mem_left ℙ hq⟩ ((forces_not_iff ℙ).2 ⟨ple_mem_left ℙ hq, hr⟩)
  · rintro ⟨⟨ε, hε⟩, ⟨ε', hε'⟩⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : ε ∈ (⊥ : LowerSet (Cond ℙ)) := h ▸ hε
      exact this
    · have hall : value ℙ φ Fin.elim0 = ⊤ := h
      have : ε' ∈ value ℙ φ Fin.elim0 := hall ▸ trivial
      exact not_forces_and_forces_not ℙ ⟨this, hε'⟩

end World

/-! ## Cohen's conditions fix the measure of the state at the empty trace -/

section Cohen

open ZFCForcing.Cohen ZFCForcing.Constructible

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]

/-- **In Cohen's world the measure is fixed, for every trace.** The sentence "the set of parts
of `ω₀` is not of cardinality `ℵ₁`" has the maximal value: the empty condition forces it. So
`ε ⇒ {Pow(St(ω₀)) ≠ ℵ₁}` holds for every trace `ε`, whichever generic part follows. -/
theorem cohen_value_not_CH : value (cohenPoset M) (∼CH_sentence) Fin.elim0 = ⊤ := by
  rw [value_eq_top_iff, forces_sentence_iff (cohenPoset M) (cohenPoset M).one_mem]
  exact fun G hG _ => cohen_models_not_CH hG

/-- The continuum hypothesis has the minimal value: no condition forces it. -/
theorem cohen_value_CH : value (cohenPoset M) CH_sentence Fin.elim0 = ⊥ := by
  refine bot_unique fun p hp => ?_
  obtain ⟨G, hpG, hG⟩ := exists_generic_filter (cohenPoset M) p.property
  have h1 := (forces_sentence_iff (cohenPoset M) p.property CH_sentence).1 hp G hG hpG
  exact absurd h1 (Sentence.realize_not _ |>.1 (cohen_models_not_CH hG))

/-- The same for Cohen's conditions over any cardinal `δ` above `ω₁`. -/
theorem cohenAt_value_not_CH {δ : M} (hδ : IsCardinalM δ) (hω₁δ : succCardM (omegaM M) ∈ₘ δ) :
    value (cohenPosetAt δ) (∼CH_sentence) Fin.elim0 = ⊤ := by
  rw [value_eq_top_iff, forces_sentence_iff (cohenPosetAt δ) (cohenPosetAt δ).one_mem]
  exact fun G hG _ => (cohenAt_models_not_CH hδ hω₁δ hG).2.2

/-- **The event fixes the measure, whatever its trace.** In Cohen's world, `ε ⇒ ¬CH` is
maximally true for every condition `ε`, in particular for the empty condition: the
measure is fixed by the *site* (the choice of conditions), before any truth is produced. -/
theorem cohen_trace_fixes_measure (ε : Cond (cohenPoset M)) :
    (LowerSet.Iic ε ⇨ value (cohenPoset M) (∼CH_sentence) Fin.elim0) = ⊤ := by
  rw [cohen_value_not_CH, himp_top]

/-- **Every point of the world fixes it alike**: every generic point affirms `¬CH`. -/
theorem cohen_point_fixes_measure {G : Set M} (hG : IsGenericFilter (cohenPoset M) G) :
    (filterPoint (isFilter_of_generic hG)).φ (value (cohenPoset M) (∼CH_sentence) Fin.elim0) :=
  (filterPoint_value hG _).2 (cohen_models_not_CH hG)

/-- **Errancy is between sites over one situation.** A denumerable situation in which the
continuum hypothesis holds (the constructible universe of a countable model) has a site,
Cohen's conditions, whose world forces its negation from the empty trace. -/
theorem sites_differ :
    ∃ (N : Type) (_ : L_ZFC.Structure N) (_ : N ⊨ ZFC) (_ : Countable N),
      N ⊨ CH_sentence ∧ value (cohenPoset N) (∼CH_sentence) Fin.elim0 = ⊤ := by
  obtain ⟨M, _, _, _, hM⟩ := exists_countable_ZFC_model
  have hL : LModel M ⊨ ZFC := LModel_models_ZFC
  exact ⟨LModel M, inferInstance, hL, inferInstance, LModel_models_CH, cohen_value_not_CH⟩

end Cohen

/-! ## Errant, but not unconstrained: Cantor and König -/

section Measure

open Cardinal Ordinal

universe u

/-- The measure `Pow(St(A))` of the state of a presentation `A`: the cardinality of its set
of parts. -/
noncomputable def pow (A : Type u) : Cardinal.{u} := #(Set A)

/-- **The state exceeds the presentation** (Cantor): the "superpower" of `St(A)` over `A`
(p. 70). -/
theorem state_exceeds (A : Type u) : #A < pow A := by
  simpa [pow, mk_set] using cantor (#A)

/-- **A finite presentation has a measured state**: `2ⁿ`, the same in every situation. There
is nothing for an event to fix, so the "errancy" of p. 69 needs an infinite `A`. -/
theorem finite_measure (A : Type u) [Finite A] : pow A = 2 ^ #A ∧ pow A < ℵ₀ := by
  refine ⟨by simp [pow, mk_set], ?_⟩
  have h1 : #A < ℵ₀ := lt_aleph0_of_finite A
  have h2 : (2 : Cardinal.{u}) < ℵ₀ := by exact_mod_cast natCast_lt_aleph0 (n := 2)
  simpa [pow, mk_set] using power_lt_aleph0 h2 h1

/-- **König**: the measure of the state of an infinite presentation has cofinality above the
presentation. -/
theorem measure_cofinality (A : Type u) [Infinite A] : #A < (pow A).ord.cof := by
  have := lt_cof_ord_power (a := #A) (b := 2) (infinite_iff.1 ‹_›) one_lt_two
  simpa [pow, mk_set] using this

/-- **The event cannot fix every measure.** The measure of the state of a countable
presentation is never `ℵ_ω`, whatever the situation. -/
theorem measure_ne_aleph_omega : pow ℕ ≠ ℵ_ ω := by
  intro h
  have h1 := measure_cofinality ℕ
  rw [h, ord_aleph] at h1
  rw [cof_omega (Ordinal.isSuccLimit_omega0), cof_omega0] at h1
  simp at h1

end Measure

/-! ## The trace across an event (Book V) -/

section Event

variable {T : Type*} [Order.Frame T] {A : Type*}

/-- **Before the event the political trace is vacuous**: the trace does not exist, so
`ε ⇒ X` is maximal for every `X`. -/
theorem trace_imp_before (C : BookV.Change T A) (x : T) :
    (C.before.E (trace C) ⇨ x) = ⊤ := by
  rw [trace_before, bot_himp]

/-- **After the event it is worth exactly the measure statement**: with `Eε = M`,
`ε ⇒ X = X`. The implication adds nothing to `{St(A) = α}` beyond its truth. -/
theorem trace_imp_after {C : BookV.Change T A} (h : C.IsEvent) (x : T) :
    (C.after.E (trace C) ⇨ x) = x := by
  rw [trace_max h, top_himp]

end Event

end PoliticalTrace

end BookI

end LogicsOfWorlds
