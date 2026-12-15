/-
Being and Event, Meditations 27–29: the constructible universe (pp. 281–314;
Appendix 4, pp. 453–455).

Over the vendored constructible library `ZFCForcing/Constructible` (Gödel's inner
model theorem `LModel_models_ZFC`, `V = L` in `L`, `L ⊨ CH`; see
`ZFCForcing/README.md`), this file checks the claims of Meditation 29 that the
library does not state in Badiou's own terms. The claim-by-claim audit is in
`paper/notes/constructible.md`.

* `defPow_empty`, `L_one`: the first levels. "The second level will be constituted
  from all the definable parts of ∅ in L₀ ... there is only one such part: {∅}.
  Therefore L₁ = {∅}" (p. 298). The conclusion is right. The sentence is a slip of
  wording: the only definable part of the void is the void, and `{∅}` is the set of
  definable parts, `D(∅)`.
* `birthL_succ`: "if y belongs to a level, it necessarily belongs to a successor
  level L_{S(β)} (try to demonstrate this ...). L_{S(β)} = D(L_β), which means that
  y is a definable part of the level L_β" (p. 299). Badiou leaves it as an exercise;
  this is the exercise. The first level that contains a set is never a limit and
  never zero, and the set is then a definable part of the level before.
* `birthL_mem_lt`, `InL_not_mem_self`, `wellFounded_of_birth`,
  `wellFounded_L_of_ordinals`: "the axiom of foundation becomes a theorem of
  V = L" (pp. 304–305). Badiou's proof (a set `a` with `a ∈ a` first appears at
  some level `L_{S(β)}`; then `a ⊆ L_β`, so `a ∈ L_β`, a contradiction) is the
  statement that the birth of a member is strictly earlier than the birth of the
  set. It uses the definition of the levels and nothing about foundation.
* `not_cardLt_powerset_succCardM`: the inequality printed on p. 308,
  `|pᴸ(ω_α)| < ω_{S(α)}`, contradicts Cantor's theorem with "no cardinal in
  between"; the argument needs `≤`. (The same sentence prints `L_{S(ω_α)}` for
  `L_{ω_{S(α)}}`; see the note.)
* `VeqL_consistent`: "the hypothesis of constructibility can never be refuted"
  (pp. 299–303): if ZFC has a model, so does ZFC together with `V = L`.

The statements of the library that Badiou's text announces are listed in the note
with their Lean names (`LModel_models_ZFC`, `LModel_models_σ_VeqL`,
`LModel_models_CH`, `InL_of_ord`, `L_M_isTransitive`, `condensation_L`).
-/
import ZFCForcing.Constructible.CH

namespace BeingAndEvent
namespace Constructibility

open FirstOrder FirstOrder.Language
open ZFCForcing ZFCForcing.L_ZFC ZFCForcing.Model ZFCForcing.Constructible

section Levels

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-! ### 1. The first levels (p. 298) -/

/-- The only definable part of the void is the void: `D(∅) = {∅}`. -/
lemma defPow_empty : defPowM (emptyM M) = singM (emptyM M) := by
  refine extM fun z => ?_
  rw [mem_singM]
  constructor
  · intro hz
    have h1 : z ⊆ₘ emptyM M := mem_powersetM.mp (defPowM_sub_powerset _ z hz)
    exact eq_emptyM_iff.mpr fun w hw => notMem_emptyM w (h1 w hw)
  · rintro rfl
    exact mem_defPowM_empty _

/-- `L₁ = {∅}` (p. 298). -/
lemma L_one : L_M (succOrdM (emptyM M)) = singM (emptyM M) := by
  rw [L_M_succ isOrdinalM_empty, L_M_zero, defPow_empty]

/-! ### 2. A set first appears at a successor level (p. 299) -/

/-- `birthL x` is the first level that contains `x`: nothing earlier contains it. -/
lemma birthL_min {x : M} (hx : InL x) : ∀ β : M, β ∈ₘ birthL x → ¬ x ∈ₘ L_M β :=
  (ordMinM_spec def2_mem_L_M hx).2.2

/-- **Badiou's exercise (p. 299).** The first level containing a constructible set
`x` is a successor `S(β)`, and `x` is then a definable part of `L_β`, that is
`x ∈ D(L_β)`. -/
theorem birthL_succ {x : M} (hx : InL x) :
    ∃ β : M, IsOrdinalM β ∧ birthL x = succOrdM β ∧ x ∈ₘ defPowM (L_M β) := by
  obtain ⟨hα, hxα⟩ := birthL_spec hx
  rcases ord_cases hα with h0 | ⟨β, hβ, hsucc⟩ | hlim
  · exfalso
    rw [h0, L_M_zero] at hxα
    exact notMem_emptyM x hxα
  · refine ⟨β, hβ, hsucc, ?_⟩
    rw [hsucc, L_M_succ hβ] at hxα
    exact hxα
  · exfalso
    rw [L_M_limit hlim, mem_sUnionM] at hxα
    obtain ⟨S, hS, hxS⟩ := hxα
    obtain ⟨γ, hγα, rfl⟩ := (mem_imageM defFn1_L_M).mp hS
    exact birthL_min hx γ hγα hxS

/-! ### 3. Foundation from the levels (pp. 304–305) -/

/-- **A member is born strictly before the set it belongs to.** If `y ∈ x` and `x` is
constructible, then `y` is constructible and `birthL y ∈ birthL x`.

This is the whole of Badiou's proof that foundation is a theorem of `V = L`: `x`
first appears at `S(β)` as a definable part of `L_β`, so `x ⊆ L_β`, so `y ∈ L_β`,
so `y` was born at `β` or before. -/
theorem birthL_mem_lt {x y : M} (hx : InL x) (hyx : y ∈ₘ x) :
    InL y ∧ birthL y ∈ₘ birthL x := by
  obtain ⟨β, hβ, hb, hdef⟩ := birthL_succ hx
  have hyβ : y ∈ₘ L_M β := mem_powersetM.mp (defPowM_sub_powerset _ x hdef) y hyx
  have hy : InL y := ⟨β, hβ, hyβ⟩
  obtain ⟨hyo, -⟩ := birthL_spec hy
  rw [hb]
  rcases ord_trichotomy hyo hβ with h | h | h
  · exact ⟨hy, mem_succOrdM.mpr (Or.inr h)⟩
  · exact ⟨hy, mem_succOrdM.mpr (Or.inl h)⟩
  · exact (birthL_min hy β h hyβ).elim

/-- **No constructible set belongs to itself** (p. 305), proved as Badiou does: if
`a ∈ a`, then `a ∈ L_β`, where `S(β)` is the first level containing `a`, which
contradicts that `S(β)` is the first. -/
theorem InL_not_mem_self {x : M} (hx : InL x) : ¬ x ∈ₘ x := by
  intro hxx
  obtain ⟨β, hβ, hb, hdef⟩ := birthL_succ hx
  have hxβ : x ∈ₘ L_M β := mem_powersetM.mp (defPowM_sub_powerset _ x hdef) x hxx
  exact birthL_min hx β (by rw [hb]; exact mem_succOrdM.mpr (Or.inl rfl)) hxβ

end Levels

/-- Birth is a rank: a relation with a map into a well-founded order, strictly
increasing along it, is well-founded. -/
theorem wellFounded_of_birth {α ι : Type*} (mem : α → α → Prop) (r : ι → ι → Prop)
    (hr : WellFounded r) (birth : α → ι) (h : ∀ x y, mem y x → r (birth y) (birth x)) :
    WellFounded mem :=
  Subrelation.wf (fun {_ _} hyx => h _ _ hyx) (InvImage.wf birth hr)

section Foundation

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- **Foundation is a theorem of `V = L`** (pp. 304–305), in its external form: if
membership is well-founded on the ordinals of `M`, it is well-founded on the
constructible sets of `M`, by the levels alone. -/
theorem wellFounded_L_of_ordinals
    (hord : WellFounded (fun a b : {α : M // IsOrdinalM α} => a.val ∈ₘ b.val)) :
    WellFounded (fun x y : LModel M => x.val ∈ₘ y.val) :=
  wellFounded_of_birth _ _ hord (fun x => ⟨birthL x.val, (birthL_spec x.property).1⟩)
    (fun x _ hyx => (birthL_mem_lt x.property hyx).2)

end Foundation

/-! ### 4. The inequality printed on p. 308 -/

section Gap

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- There is no cardinality strictly between a cardinal `κ` and its successor cardinal. -/
lemma not_cardLt_between {κ X : M} (hκ : IsCardinalM κ) (h₁ : CardLtM κ X)
    (h₂ : CardLtM X (succCardM κ)) : False := by
  have hs := succCardM_spec hκ
  have e1 : cardM κ ∈ₘ cardM X := cardM_lt_iff.mpr h₁
  have e2 : cardM X ∈ₘ cardM (succCardM κ) := cardM_lt_iff.mpr h₂
  rw [cardM_eq_self hκ] at e1
  rw [cardM_eq_self hs.1] at e2
  exact mem_irreflM κ (hs.2.2.2 _ e2 (cardM_isCardinal X) κ e1)

/-- **The strict inequality printed on p. 308 cannot be right.** Badiou argues: since
`pᴸ(ω_α) ⊂ L_{ω_{S(α)}}` and `|L_{ω_{S(α)}}| = ω_{S(α)}`, "`|pᴸ(ω_α)| < ω_{S(α)}`.
Given that Cantor's theorem tells us `ω_α < |p(ω_α)|`, it is evident that `|p(ω_α)|` is
necessarily equal to `ω_{S(α)}`, because 'between' `ω_α` and `ω_{S(α)}` there is no
cardinal." For the conclusion the first inequality must be `≤`. With `<`, as printed, the
two facts he combines are contradictory (any model of ZFC, in particular `L`). -/
theorem not_cardLt_powerset_succCardM {κ : M} (hκ : IsCardinalM κ) :
    ¬ CardLtM (powersetM κ) (succCardM κ) :=
  fun h => not_cardLt_between hκ (cantor_cardLtM κ) h

end Gap

/-! ### 5. `V = L` can never be refuted (pp. 299–303) -/

/-- **The hypothesis of constructibility is consistent** (relative to ZFC): if ZFC
has a model `M`, then its constructible universe `LModel M` is a model of ZFC in which
every set is constructible (`σ_VeqL`, the library's first-order rendering of
`V = L`). -/
theorem VeqL_consistent : Consistent ZFC → Consistent (insert σ_VeqL ZFC) := by
  rintro ⟨M⟩
  have : Nonempty (LModel M) := ⟨⟨emptyM M, InL_empty⟩⟩
  have : LModel M ⊨ ZFC := LModel_models_ZFC
  have : LModel M ⊨ insert σ_VeqL ZFC := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with rfl | hZFC
    · exact LModel_models_σ_VeqL (M := M)
    · exact Theory.realize_sentence_of_mem ZFC hZFC
  exact consistent_of_model (insert σ_VeqL ZFC) (LModel M)

end Constructibility
end BeingAndEvent
