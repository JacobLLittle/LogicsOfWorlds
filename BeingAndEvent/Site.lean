/-
Being and Event, Meditations 16–18: evental sites, historical situations, and
the prohibition of the event by the axiom of foundation.
-/
import BeingAndEvent.Nature

namespace BeingAndEvent
open ZFSet

/-- An *evental site* in the situation `α` (Meditation 16): a multiple that is
presented in `α`, is not the void, and none of whose elements are presented
in `α`. Badiou: "totally abnormal", "on the edge of the void". -/
def IsSite (X α : ZFSet) : Prop := X ∈ α ∧ X ≠ ∅ ∧ ∀ y ∈ X, y ∉ α

/-- A *historical* situation presents at least one evental site. -/
def Historical (α : ZFSet) : Prop := ∃ X, IsSite X α

/-- An element of `α` is *founding* (on the edge of the void relative to `α`)
when it has no element in common with `α`. This is what the axiom of
foundation provides. -/
def Founding (X α : ZFSet) : Prop := X ∈ α ∧ ∀ y ∈ X, y ∉ α

theorem isSite_iff {X α : ZFSet} : IsSite X α ↔ Founding X α ∧ X ≠ ∅ :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩

/-- **Foundation** read as Badiou reads it (Meditation 18): every non-empty
multiple presents an element on the edge of the void relative to it. -/
theorem exists_founding {α : ZFSet} (h : α ≠ ∅) : ∃ X, Founding X α := by
  obtain ⟨X, hX, hdisj⟩ := regularity α h
  refine ⟨X, hX, fun y hy hyα => ?_⟩
  have : y ∈ α ∩ X := mem_inter.2 ⟨hyα, hy⟩
  rw [hdisj] at this; exact notMem_empty _ this

/-- **No evental sites in normal situations.** If every presented term is
also represented, the only founding element is the void, which is not a
site. -/
theorem not_historical_of_normal {α : ZFSet} (h : NormalSituation α) : ¬ Historical α := by
  rintro ⟨X, hX, hne, hedge⟩
  apply hne
  exact (eq_empty X).2 fun y hy => hedge y hy ((h X hX).2 hy)

/-- **Nature is not historical** (Meditation 16): no natural multiple
presents an evental site. -/
theorem not_historical_of_natural {α : ZFSet} (h : Natural α) : ¬ Historical α :=
  not_historical_of_normal h.1

/-- What foundation actually yields: every non-empty situation is historical
or presents the void. Foundation alone does not make every multiple
historical: the founding element of a natural multiple is always `∅`. -/
theorem historical_or_void_mem {α : ZFSet} (h : α ≠ ∅) : Historical α ∨ ∅ ∈ α := by
  obtain ⟨X, hX, hedge⟩ := exists_founding h
  by_cases hX0 : X = ∅
  · exact Or.inr (hX0 ▸ hX)
  · exact Or.inl ⟨X, hX, hX0, hedge⟩

/-- If a situation does not present the void, foundation makes it historical. -/
theorem historical_of_void_notMem {α : ZFSet} (h : α ≠ ∅) (h0 : ∅ ∉ α) : Historical α :=
  (historical_or_void_mem h).resolve_right h0

/-- Being a site is relative to a situation: any non-empty multiple is a site
in its own singleton situation. -/
theorem isSite_singleton {X : ZFSet} (hX : X ≠ ∅) : IsSite X {X} :=
  ⟨mem_singleton.2 rfl, hX, fun y hy hyX => by
    rw [mem_singleton.1 hyX] at hy; exact mem_irrefl X hy⟩

/-- ... but the same multiple is never a site in a situation that also
presents its elements, such as `X ∪ {X}`. -/
theorem not_isSite_succ {X : ZFSet} : ¬ IsSite X (insert X X) := by
  rintro ⟨-, hne, hedge⟩
  obtain ⟨y, hy⟩ := (eq_empty_or_nonempty X).resolve_left hne
  exact hedge y hy (mem_insert_of_mem _ hy)

/-- The smallest historical situation: `{{∅}}`, whose site is `{∅}`. -/
theorem historical_example : Historical {{∅}} :=
  ⟨{∅}, isSite_singleton fun h => by
    have : (∅ : ZFSet) ∈ ({∅} : ZFSet) := mem_singleton.2 rfl
    rw [h] at this; exact notMem_empty _ this⟩

/-! ### The matheme of the event (Meditations 17–18)

Badiou writes the event at the site `X` as `e_X = {x ∈ X, e_X}`: it presents
the elements of its site and itself. -/

/-- `e` is an event at the site `X`: its elements are those of `X` together
with `e` itself. -/
def IsEventAt (e X : ZFSet) : Prop := ∀ z, z ∈ e ↔ z ∈ X ∨ z = e

/-- **Ontology forbids the event.** In ZF (with foundation) no multiple is an
event at any site, because an event belongs to itself. -/
theorem no_event (X : ZFSet) : ¬ ∃ e, IsEventAt e X :=
  fun ⟨e, he⟩ => mem_irrefl e ((he e).2 (Or.inr rfl))

/-- The obstruction is exactly self-belonging: any multiple that belongs to
itself and to nothing else from outside `X` would be one. -/
theorem isEventAt_iff {e X : ZFSet} : IsEventAt e X ↔ e = insert e X := by
  constructor
  · intro h; ext z; rw [h z, mem_insert_iff]; tauto
  · intro h z; conv_lhs => rw [h]
    rw [mem_insert_iff]; tauto

end BeingAndEvent
