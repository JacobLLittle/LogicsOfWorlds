/-
Being and Event, Meditations 7–9 and 26: belonging and inclusion, the state
of a situation, the point of excess, and the errancy of the excess.

* An element `x ∈ α` is *presented* (belongs to) the situation `α`.
* A part `x ⊆ α` is *represented* (included in) `α`.
* The *state* of `α` counts the parts of `α`: it is the power set `𝒫 α`.
-/
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import BeingAndEvent.Void

namespace BeingAndEvent
open ZFSet Cardinal

/-- The state of the situation `α`: the count of its parts. -/
def state (α : ZFSet) : ZFSet := powerset α

theorem mem_state {α x : ZFSet} : x ∈ state α ↔ x ⊆ α := mem_powerset

/-! ### Badiou's typology of terms (Meditation 8) -/

/-- Normal: presented and represented. -/
def Normal (x α : ZFSet) : Prop := x ∈ α ∧ x ⊆ α
/-- Singular: presented but not represented. -/
def Singular (x α : ZFSet) : Prop := x ∈ α ∧ ¬ x ⊆ α
/-- Excrescent: represented but not presented. -/
def Excrescent (x α : ZFSet) : Prop := x ⊆ α ∧ x ∉ α

/-- Every element of a situation is normal or singular, never both. -/
theorem normal_or_singular {x α : ZFSet} (h : x ∈ α) : Normal x α ∨ Singular x α := by
  by_cases hs : x ⊆ α
  · exact Or.inl ⟨h, hs⟩
  · exact Or.inr ⟨h, hs⟩

/-! ### The theorem of the point of excess (Meditation 7) -/

/-- **Theorem of the point of excess.** Every situation has a part that it
does not present: the state always exceeds the situation. Badiou's proof,
via the Russell part, uses no foundation. -/
theorem point_of_excess (α : ZFSet) : ∃ x, Excrescent x α :=
  ⟨russellPart α, sep_subset, russellPart_notMem α⟩

/-- Under foundation the excess is more blunt: the situation itself is always
an excrescence of itself. -/
theorem self_excrescent (α : ZFSet) : Excrescent α α := ⟨subset_rfl, mem_irrefl α⟩

/-- The void is an excrescence of the void: the state of `∅` is `{∅}`, and
the empty situation already has a part it does not present. -/
theorem void_excrescent_void : Excrescent ∅ ∅ := self_excrescent ∅

/-- The state is not included in the situation. -/
theorem state_not_subset (α : ZFSet) : ¬ state α ⊆ α :=
  fun h => mem_irrefl α (h (mem_state.2 subset_rfl))

/-- The state re-counts every presented term, as its singleton. -/
theorem singleton_mem_state {α x : ZFSet} (h : x ∈ α) : {x} ∈ state α :=
  mem_state.2 fun _ hz => (mem_singleton.1 hz) ▸ h

/-! ### The excess is quantitative: Cantor (Meditation 26) -/

/-- The state of a situation is strictly larger than the situation: Cantor's
theorem for `ZFSet`. -/
theorem card_lt_card_state (α : ZFSet) : card α < card (state α) := by
  rw [state, card_powerset]; exact cantor _

/-! ### What ZFC still says about the size of the excess (Meditation 26)

Badiou reads Easton's theorem as saying that the excess of the state over
the situation is "errant": beyond a few constraints, nothing in ZFC fixes
the size of `2^κ`. The constraints that *are* theorems of ZFC are below;
Easton's theorem (not formalizable here, it needs forcing over models of ZFC)
says that for regular `κ` they are the only ones. -/

/-- Constraint 1 (Cantor): the excess is real. -/
theorem easton_cantor (κ : Cardinal) : κ < 2 ^ κ := cantor κ

/-- Constraint 2 (monotonicity): a larger situation has a larger-or-equal state. -/
theorem easton_monotone {κ μ : Cardinal} (h : κ ≤ μ) : (2 : Cardinal) ^ κ ≤ 2 ^ μ :=
  power_le_power_left two_ne_zero h

/-- Constraint 3 (König): the cofinality of `2^κ` exceeds `κ`. -/
theorem easton_koenig {κ : Cardinal} (h : ℵ₀ ≤ κ) : κ < ((2 : Cardinal) ^ κ).ord.cof :=
  lt_cof_ord_power h one_lt_two

/-- So the state of an infinite situation can never have a size of
cofinality at most the size of the situation. -/
theorem two_power_ne_of_cof_le {κ μ : Cardinal} (h : ℵ₀ ≤ κ) (hμ : μ.ord.cof ≤ κ) :
    (2 : Cardinal) ^ κ ≠ μ := by
  rintro rfl
  exact (easton_koenig h).not_ge hμ

/-- The standard instance: the continuum is not `ℵ_ω`. The errancy of the
state of the denumerable is not total. -/
theorem continuum_ne_aleph_omega : (2 : Cardinal) ^ ℵ₀ ≠ ℵ_ Ordinal.omega0 := by
  apply two_power_ne_of_cof_le le_rfl
  rw [ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]

end BeingAndEvent

namespace BeingAndEvent
open Cardinal Order

/-! ### Badiou's paraphrase of Easton is narrower than Easton (Meditation 26)

Badiou (p. 279): for `λ = ω₀` or a successor, "it is coherent with the Ideas of
the multiple to choose, as the value of `|p(λ)|` ... any cardinal `π`,
provided that it is superior to `λ` and that it is a successor cardinal."
Easton's actual condition is König's: `cf(π) > λ`. Every successor above `λ`
meets it, but so do some limit cardinals, so the errancy is wider than
Badiou says. -/

/-- Every successor cardinal above an infinite `κ` meets König's constraint. -/
theorem koenig_of_succ {κ ν : Cardinal} (hκ : ℵ₀ ≤ κ) (h : κ < succ ν) :
    κ < (succ ν).ord.cof := by
  have hν : ℵ₀ ≤ ν := by
    by_contra hν
    rw [not_le] at hν
    have : succ ν ≤ ℵ₀ := succ_le_of_lt hν
    exact absurd (h.trans_le this) (not_lt.2 hκ)
  rwa [(Cardinal.isRegular_succ hν).cof_ord]

/-- `ℵ_{ω₁}` is a limit cardinal, not a successor. -/
theorem aleph_omega_one_not_succ (c : Cardinal) : succ c ≠ ℵ_ (Ordinal.omega.{0} 1) :=
  (isNormal_aleph.map_isSuccLimit (Cardinal.isSuccLimit_omega 1)).succ_ne c

/-- ... and yet it satisfies every constraint ZFC places on `2^ℵ₀`: it exceeds
`ℵ₀`, and its cofinality `ℵ₁` exceeds `ℵ₀`. Easton's theorem makes
`2^ℵ₀ = ℵ_{ω₁}` consistent; Badiou's "successor" clause excludes it. -/
theorem aleph_omega_one_meets_koenig :
    ℵ₀ < ℵ_ (Ordinal.omega.{0} 1) ∧ ℵ₀ < (ℵ_ (Ordinal.omega.{0} 1)).ord.cof := by
  have hlim : IsSuccLimit (Ordinal.omega.{0} 1) := Cardinal.isSuccLimit_omega 1
  refine ⟨aleph0_lt_aleph.2 hlim.bot_lt, ?_⟩
  rw [ord_aleph, Ordinal.cof_omega hlim, cof_omega_one]
  exact aleph0_lt_aleph_one

end BeingAndEvent
