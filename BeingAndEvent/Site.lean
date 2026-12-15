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

namespace BeingAndEvent
open ZFSet

/-! ### Founded by the void alone (Meditation 18, §4)

Badiou (p. 188): "In general, the void alone founds an ordinal; more generally,
it alone founds a transitive set (this is an easy exercise tied to the
definition of transitivity)." And: "a pure multiple is natural (is an
ordinal) if it is founded by the void alone, and if everything which belongs
to it is equally founded by the void alone." -/

/-- The only founding element (the only "Other") of `α` is the void. -/
def FoundedByVoidAlone (α : ZFSet) : Prop := ∀ β, Founding β α → β = ∅

theorem foundedByVoidAlone_iff_not_historical {α : ZFSet} :
    FoundedByVoidAlone α ↔ ¬ Historical α := by
  constructor
  · rintro h ⟨X, hX⟩
    exact (isSite_iff.1 hX).2 (h X (isSite_iff.1 hX).1)
  · intro h β hβ
    by_contra hne
    exact h ⟨β, isSite_iff.2 ⟨hβ, hne⟩⟩

/-- Badiou's "easy exercise": the void alone founds a transitive set. -/
theorem foundedByVoidAlone_of_isTransitive {α : ZFSet} (h : α.IsTransitive) :
    FoundedByVoidAlone α :=
  foundedByVoidAlone_iff_not_historical.2
    (not_historical_of_normal (normalSituation_iff_isTransitive.2 h))

/-- Natural multiples are void-foundations of void-foundations, all the way down. -/
theorem Natural.hereditarily_foundedByVoidAlone {α : ZFSet} (h : Natural α) :
    Hereditarily FoundedByVoidAlone α := by
  induction α using inductionOn with
  | h α ih =>
    rw [hereditarily_iff]
    exact ⟨foundedByVoidAlone_of_isTransitive
      (normalSituation_iff_isTransitive.1 h.1), fun y hy => ih y hy (h.mem hy)⟩

/-- The von Neumann `1 = {∅}` and `2 = {∅, 1}`. -/
def vnOne : ZFSet := insert ∅ ∅
def vnTwo : ZFSet := insert vnOne vnOne

/-- A multiple that is not natural, though it and everything in it (at every
depth) is founded by the void alone: `{∅, 2}`. -/
def voidFoundedNonNatural : ZFSet := {∅, vnTwo}

theorem vnOne_ne_void : vnOne ≠ ∅ := fun h => by
  have : (∅ : ZFSet) ∈ vnOne := mem_insert _ _
  rw [h] at this; exact notMem_empty _ this

theorem vnOne_ne_vnTwo : vnOne ≠ vnTwo := fun h => by
  have : vnOne ∈ vnTwo := mem_insert _ _
  rw [← h] at this; exact mem_irrefl _ this

theorem natural_vnTwo : Natural vnTwo := (natural_void.succ).succ

/-- Counterexample to the characterization on p. 189: `{∅, 2}` is founded by
the void alone, and so is everything in its transitive closure, but it is not
an ordinal (it presents `2` without presenting `1 ∈ 2`). Transitivity
(normality) is not captured by void-foundation. -/
theorem voidFoundedNonNatural_spec :
    Hereditarily FoundedByVoidAlone voidFoundedNonNatural ∧ ¬ Natural voidFoundedNonNatural := by
  constructor
  · rw [hereditarily_iff]
    refine ⟨fun β ⟨hβ, hedge⟩ => ?_, fun y hy => ?_⟩
    · rcases mem_pair.1 hβ with rfl | rfl
      · rfl
      · exact absurd (mem_pair.2 (Or.inl rfl)) (hedge ∅ (mem_insert_of_mem _ (mem_insert _ _)))
    · rcases mem_pair.1 hy with rfl | rfl
      · exact natural_void.hereditarily_foundedByVoidAlone
      · exact natural_vnTwo.hereditarily_foundedByVoidAlone
  · intro h
    have h1 : vnOne ∈ voidFoundedNonNatural :=
      (h.1 vnTwo (mem_pair.2 (Or.inr rfl))).2 (mem_insert _ _)
    rcases mem_pair.1 h1 with h1 | h1
    · exact vnOne_ne_void h1
    · exact vnOne_ne_vnTwo h1

end BeingAndEvent
