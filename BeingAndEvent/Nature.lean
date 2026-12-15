/-
Being and Event, Meditations 11–15: nature, natural multiples, infinity.

Badiou calls a situation *normal* when all its elements are normal (presented
and represented), i.e. when it is a transitive set, and calls a multiple
*natural* when it is normal and all its elements are normal too. He then
identifies natural multiples with von Neumann ordinals.
-/
import Mathlib.SetTheory.ZFC.Ordinal
import BeingAndEvent.Excess

namespace BeingAndEvent
open ZFSet

/-- A normal situation: every presented term is also represented. -/
def NormalSituation (α : ZFSet) : Prop := ∀ x ∈ α, Normal x α

theorem normalSituation_iff_isTransitive {α : ZFSet} :
    NormalSituation α ↔ α.IsTransitive :=
  ⟨fun h x hx => (h x hx).2, fun h x hx => ⟨hx, h.subset_of_mem hx⟩⟩

/-- Badiou's definition of a natural multiple: a normal situation all of whose
elements are normal situations. -/
def Natural (α : ZFSet) : Prop := NormalSituation α ∧ ∀ x ∈ α, NormalSituation x

/-- Badiou's natural multiples are exactly the von Neumann ordinals. -/
theorem natural_iff_isOrdinal {α : ZFSet} : Natural α ↔ α.IsOrdinal := by
  simp only [Natural, normalSituation_iff_isTransitive]
  exact isOrdinal_iff_forall_mem_isTransitive.symm

/-- Homogeneity of nature: what a natural multiple presents is natural. -/
theorem Natural.mem {α x : ZFSet} (h : Natural α) (hx : x ∈ α) : Natural x :=
  natural_iff_isOrdinal.2 ((natural_iff_isOrdinal.1 h).mem hx)

/-- Natural multiples are totally ordered by belonging ("nature is
connected"). -/
theorem natural_trichotomy {α β : ZFSet} (hα : Natural α) (hβ : Natural β) :
    α ∈ β ∨ α = β ∨ β ∈ α :=
  (natural_iff_isOrdinal.1 hα).mem_trichotomous (natural_iff_isOrdinal.1 hβ)

/-- Minimality principle: any non-empty multiple of natural multiples has an
element included in all the others (its least element). -/
theorem natural_minimal {A : ZFSet} (hA : A ≠ ∅) (hnat : ∀ x ∈ A, Natural x) :
    ∃ μ ∈ A, ∀ x ∈ A, μ ⊆ x := by
  obtain ⟨μ, hμ, hdisj⟩ := regularity A hA
  refine ⟨μ, hμ, fun x hx => ?_⟩
  have hxo := natural_iff_isOrdinal.1 (hnat x hx)
  have hμo := natural_iff_isOrdinal.1 (hnat μ hμ)
  refine (IsOrdinal.notMem_iff_subset hxo hμo).1 fun hxμ => ?_
  have : x ∈ A ∩ μ := mem_inter.2 ⟨hx, hxμ⟩
  rw [hdisj] at this
  exact notMem_empty _ this

/-- **"Nature does not exist"** (Meditation 12): no multiple presents every
natural multiple (Burali-Forti). -/
theorem nature_does_not_exist : ¬ ∃ N : ZFSet, ∀ α, Natural α → α ∈ N := by
  rintro ⟨N, hN⟩
  set O := N.sep Natural
  have hO : Natural O := by
    rw [natural_iff_isOrdinal, isOrdinal_iff_forall_mem_isOrdinal]
    refine ⟨fun y hy z hz => ?_, fun y hy => natural_iff_isOrdinal.1 (mem_sep.1 hy).2⟩
    have hyn : Natural y := (mem_sep.1 hy).2
    exact mem_sep.2 ⟨hN z (hyn.mem hz), hyn.mem hz⟩
  exact mem_irrefl O (mem_sep.2 ⟨hN O hO, hO⟩)

/-- The void is natural: it is the first natural multiple. -/
theorem natural_void : Natural ∅ := natural_iff_isOrdinal.2 isOrdinal_empty

/-- The successor `α ∪ {α}` of a natural multiple is natural. -/
theorem Natural.succ {α : ZFSet} (h : Natural α) : Natural (insert α α) :=
  natural_iff_isOrdinal.2 (isOrdinal_succ (natural_iff_isOrdinal.1 h))

/-- A natural multiple presents the void as soon as it presents anything:
nature is founded by the void. -/
theorem Natural.void_mem {α : ZFSet} (h : Natural α) (hne : α ≠ ∅) : ∅ ∈ α := by
  obtain ⟨μ, hμ, hmin⟩ := natural_minimal (A := α) hne fun x hx => h.mem hx
  have : μ = ∅ := (eq_empty μ).2 fun z hz =>
    mem_irrefl z (hmin z ((h.1 μ hμ).2 hz) hz)
  exact this ▸ hμ

/-! ### Infinity (Meditations 13–15)

Badiou states the axiom of infinity as "there exists a limit ordinal": a
natural multiple that is non-empty and closed under succession. -/

/-- A limit natural multiple: non-empty, and presents the successor of each
of its elements. -/
def Limit (α : ZFSet) : Prop := Natural α ∧ α ≠ ∅ ∧ ∀ x ∈ α, insert x x ∈ α

/-- The axiom of infinity in Badiou's form holds in `ZFSet`: `ω` (as the
von Neumann ordinal) is a limit natural multiple. -/
theorem exists_limit : ∃ α, Limit α := by
  refine ⟨(Ordinal.omega0).toZFSet, natural_iff_isOrdinal.2 (ZFSet.isOrdinal_toZFSet _),
    ?_, fun x hx => ?_⟩
  · intro h
    have : (0 : Ordinal).toZFSet ∈ (Ordinal.omega0).toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.2 Ordinal.omega0_pos
    rw [h] at this; exact notMem_empty _ this
  · obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    rw [← Ordinal.toZFSet_add_one]
    exact Ordinal.toZFSet_mem_toZFSet_iff.2
      (Ordinal.isSuccLimit_omega0.add_one_lt ha)

end BeingAndEvent
