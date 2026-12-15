/-
Being and Event, Meditations 1–5: the one is not, the void, and the axioms.

Badiou's ontology is Zermelo–Fraenkel set theory read as the discourse of
"pure multiplicity". We use Mathlib's `ZFSet`, a model of ZFC built inside
Lean's type theory, as the "situation of ontology".
-/
import Mathlib.SetTheory.ZFC.Ordinal

namespace BeingAndEvent
open ZFSet

/-! ### The void is unique (Meditation 4–5)

Badiou: the void is "the proper name of being". Being a *proper* name
requires uniqueness, and uniqueness is exactly what extensionality gives. -/

/-- Any two multiples that present nothing are the same multiple: the void is
unique. This is the only reason "∅" can be a proper name. -/
theorem void_unique {x y : ZFSet} (hx : ∀ z, z ∉ x) (hy : ∀ z, z ∉ y) : x = y := by
  rw [(eq_empty x).2 hx, (eq_empty y).2 hy]

/-- The void is included in every multiple ("the void is universally
included", Meditation 7). -/
theorem void_subset (x : ZFSet) : (∅ : ZFSet) ⊆ x := empty_subset x

/-- The void is the only multiple included in every multiple. -/
theorem eq_void_of_subset_all {v : ZFSet} (h : ∀ x : ZFSet, v ⊆ x) : v = ∅ :=
  (eq_empty v).2 fun z hz => notMem_empty z (h ∅ hz)

/-! ### Separation and the inconsistency of the whole (Meditation 3)

Badiou reads Russell's paradox as showing that "the existence of a multiple
is not inferred from language": a property only separates a part from a
multiple that is *already* given. -/

/-- The Russell part of `α`: the elements of `α` that do not belong to themselves. -/
def russellPart (α : ZFSet) : ZFSet := α.sep fun β => β ∉ β

theorem mem_russellPart {α β : ZFSet} : β ∈ russellPart α ↔ β ∈ α ∧ β ∉ β := mem_sep

/-- The Russell part of `α` is never an element of `α`. The proof uses only
separation, not foundation. -/
theorem russellPart_notMem (α : ZFSet) : russellPart α ∉ α := by
  intro h
  by_cases hr : russellPart α ∈ russellPart α
  · exact (mem_russellPart.1 hr).2 hr
  · exact hr (mem_russellPart.2 ⟨h, hr⟩)

/-- There is no multiple of all multiples. -/
theorem no_universal_multiple : ¬ ∃ U : ZFSet, ∀ x, x ∈ U :=
  fun ⟨U, hU⟩ => russellPart_notMem U (hU _)

/-- Language alone does not make a multiple exist: there is no multiple of
exactly the non-self-belonging multiples. -/
theorem no_russell_multiple : ¬ ∃ R : ZFSet, ∀ x, x ∈ R ↔ x ∉ x := by
  rintro ⟨R, hR⟩
  by_cases h : R ∈ R
  · exact (hR R).1 h h
  · exact h ((hR R).2 h)

/-- Under foundation the Russell part is the whole multiple: no multiple
belongs to itself, so the "reflexive" condition separates nothing. -/
theorem russellPart_eq_self (α : ZFSet) : russellPart α = α := by
  ext β
  simp only [mem_russellPart, and_iff_left_iff_imp]
  exact fun _ => mem_irrefl β

end BeingAndEvent
