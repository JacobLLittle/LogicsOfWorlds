import LogicsOfWorlds.BookV.Event
import Mathlib.Order.Atoms
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-!
# Book V follow-up: partial sublation

In the two-indexing reading of the event (`BookV/Event.lean`), the equation
`(EA ⇒ EØA) = M` compares the existence of the site at the flash with the
existence of the inexistent afterwards. Nothing in that reading forces the
inexistent to jump all the way from `µ` to `M`. This file studies the
intermediate cases.

* The **degree of sublation** of a change is `E_after(Ø)`, how far the
  inexistent rises.
* For a singularity, the value `EA ⇒ EØA` *is* the degree of sublation
  (`sublationValue_of_singularity`). So among singularities, events are
  exactly the changes of maximal degree, and weak singularities are the
  rest: Badiou's binary weak/strong is the coarsening of a scale.
* For a fact of degree `p`, the sublation equation holds exactly when the
  inexistent rises to at least `p` (`Change.fact_partial_sublation`).
  Badiou rules this out by stipulation ("a fact … behaves like a
  modification", p. 393). `PartialExample` shows it is consistent with
  everything else he requires: both indexings obey the postulate of
  materialism, the inexistent was unique, and the fact raises it to exactly
  its own degree.
-/

namespace LogicsOfWorlds

namespace BookV

namespace Change

variable {T : Type*} [Order.Frame T] {A : Type*} (C : Change T A)

/-- The **degree of sublation**: the existence of the old inexistent after the
change. -/
def sublationDegree : T := C.after.E C.inex

/-- For a singularity, the value `EA ⇒ EØA` is the degree of sublation. -/
theorem sublationValue_of_singularity (hs : IsSingularity C.before C.site) :
    C.sublationValue = C.sublationDegree := by
  rw [sublationValue, show C.before.E C.site = ⊤ from hs, top_himp, sublationDegree]

/-- Events are the singularities of maximal sublation degree. -/
theorem isEvent_iff_degree :
    C.IsEvent ↔ IsSingularity C.before C.site ∧ C.sublationDegree = ⊤ :=
  C.isEvent_iff

/-- A **partial sublation of degree `d`**: the site's existence at the flash
entails the inexistent's existence afterwards (`(EA ⇒ EØA) = M`), and the
inexistent rises to exactly `d`. An event is a partial sublation of degree
`M` by a singularity. -/
def PartialSublation (d : T) : Prop := C.sublationValue = ⊤ ∧ C.sublationDegree = d

/-- A change partially sublates to degree `d` iff `d` is at least the
existence of the site: the inexistent must rise at least as high as the site
was intense. -/
theorem partialSublation_iff {d : T} (hd : C.sublationDegree = d) :
    C.PartialSublation d ↔ C.before.E C.site ≤ d := by
  rw [PartialSublation, sublationValue_eq_top_iff, ← sublationDegree, hd]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-- The sublation value only grows as the inexistent rises. -/
theorem sublationValue_mono {C C' : Change T A} (hs : C.before.E C.site = C'.before.E C'.site)
    (hd : C.sublationDegree ≤ C'.sublationDegree) : C.sublationValue ≤ C'.sublationValue := by
  simp only [sublationValue, hs]
  exact himp_le_himp_left hd

/-- …and shrinks as the site becomes more intense: a more intense site makes
a given rise of the inexistent count for less. -/
theorem sublationValue_anti {C C' : Change T A}
    (hs : C.before.E C.site ≤ C'.before.E C'.site)
    (hd : C.sublationDegree = C'.sublationDegree) : C'.sublationValue ≤ C.sublationValue := by
  have hd' : C.after.E C.inex = C'.after.E C'.inex := hd
  simp only [sublationValue, hd']
  exact himp_le_himp_right hs

end Change

/-! ## Diagonal objects

To build examples over an arbitrary transcendental we use objects in which
distinct elements are absolutely different, `Id(x, y) = µ` for `x ≠ y`, and
`Id(x, x) = e(x)`. -/

namespace Diag

variable {T : Type*} [Order.Frame T] {A : Type*} [DecidableEq A]

/-- The diagonal object with existence `e`. -/
def obj (e : A → T) : Appearing T A where
  Id x y := if x = y then e x else ⊥
  symm x y := by
    by_cases h : x = y
    · subst h; rfl
    · simp [h, Ne.symm h]
  trans x y z := by
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp
      · simp [hxz]
    · simp [hxy]

theorem E_obj (e : A → T) (x : A) : (obj e).E x = e x := by
  simp [Appearing.E, obj]

/-- A diagonal object in which at most one element `s` exists, to a degree
that is `µ` or an isolate (an atom of `T`), and in which some element
inexists, obeys the postulate of materialism. -/
theorem materialist (e : A → T) (z s : A) (hz : e z = ⊥) (hother : ∀ x, x ≠ s → e x = ⊥)
    (hs : IsAtom (e s)) : (obj e).Materialist := by
  intro α hα
  have hle : ∀ x, α x ≤ e x := fun x => by
    have := hα.ax2 x x
    simpa [obj] using this
  have hzero : ∀ x, x ≠ s → α x = ⊥ := fun x hx => le_bot_iff.mp ((hle x).trans (hother x hx).le)
  rcases hs.le_iff.mp (hle s) with h | h
  · refine ⟨z, funext fun x => ?_⟩
    simp only [Appearing.atomOf, obj]
    by_cases hxs : x = s
    · subst hxs; rw [h]; split_ifs with hzx
      · exact hz.symm
      · rfl
    · rw [hzero x hxs]; split_ifs with hzx
      · exact hz.symm
      · rfl
  · refine ⟨s, funext fun x => ?_⟩
    simp only [Appearing.atomOf, obj]
    by_cases hxs : x = s
    · subst hxs; rw [h]; simp
    · rw [hzero x hxs]; simp [Ne.symm hxs]

end Diag

/-! ## Example: a fact that partially sublates the inexistent

Transcendental: `Set Bool`, the Boolean algebra of four degrees
`∅ < {true}, {false} < {true, false}`. Multiple: `A = {Ø, s}`.
Before: `s` exists to the degree `p = {true}`, which is neither `µ` nor `M`,
so `s` is a **fact** in Badiou's sense; `Ø` is the unique inexistent.
After: `Ø` exists to the degree `p` and `s` inexists.

Both indexings obey the postulate of materialism, and the sublation equation
`(EA ⇒ EØA) = M` holds, with the inexistent rising to exactly `p`. So a fact
can do, to its own degree, what an event does absolutely. -/

namespace PartialExample

/-- The degree of the fact. -/
def p : Set Bool := {true}

theorem p_atom : IsAtom p := Set.isAtom_singleton true

/-- Existence before: only `s = 1` exists, to degree `p`. -/
def eB : Fin 2 → Set Bool := fun i => if i = 1 then p else ⊥

/-- Existence after: only `Ø = 0` exists, to degree `p`. -/
def eA : Fin 2 → Set Bool := fun i => if i = 0 then p else ⊥

/-- `0 = Ø`, `1 = s`. -/
def C : Change (Set Bool) (Fin 2) where
  before := Diag.obj eB
  after := Diag.obj eA
  site := 1
  inex := 0
  inex_before := by
    change (Diag.obj eB).E 0 = ⊥
    rw [Diag.E_obj]; simp [eB]

theorem before_materialist : C.before.Materialist :=
  Diag.materialist _ 0 1 (by simp [eB]) (fun x hx => by simp [eB, hx]) (by simpa [eB] using p_atom)

theorem after_materialist : C.after.Materialist :=
  Diag.materialist _ 1 0 (by simp [eA]) (fun x hx => by simp [eA, hx]) (by simpa [eA] using p_atom)

/-- Before the change, the site is a fact of degree `p`, strictly between `µ`
and `M`. -/
theorem site_is_fact : C.before.E C.site = p ∧ p ≠ ⊥ ∧ p ≠ ⊤ := by
  refine ⟨by change (Diag.obj eB).E 1 = p; rw [Diag.E_obj]; simp [eB], p_atom.1, ?_⟩
  intro h
  have : false ∈ p := h ▸ Set.mem_univ false
  simp [p] at this

/-- The inexistent was unique. -/
theorem inex_unique : ∀ x, IsInexistent C.before x → x = C.inex := by
  intro x hx
  change (Diag.obj eB).E x = ⊥ at hx
  rw [Diag.E_obj] at hx
  fin_cases x
  · rfl
  · exact absurd hx p_atom.1

/-- The fact partially sublates the inexistent, to exactly its own degree. -/
theorem partial_sublation : C.PartialSublation p := by
  have hd : C.sublationDegree = p := by
    change (Diag.obj eA).E 0 = p
    rw [Diag.E_obj]; simp [eA]
  rw [C.partialSublation_iff hd, site_is_fact.1]

/-- It is not an event. -/
theorem not_event : ¬ C.IsEvent := fun h => site_is_fact.2.2 (site_is_fact.1 ▸ h.1)

end PartialExample

end BookV

end LogicsOfWorlds
