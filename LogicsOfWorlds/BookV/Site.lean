import Mathlib.SetTheory.ZFC.Basic

/-!
# Book V: the ontology of the site (LoW pp. 366–369, 390–391)

"In what concerns the thinking of its pure being, a site is simply a
multiple to which it happens that it is an element of itself" (p. 366).
"The axiom of foundation forbids self-belonging. It is thus a law of being
that no multiple may enter into its own composition. The notation `A ∈ A`
is that of an ontological (mathematical) impossibility" (p. 391).

Mathlib's `ZFSet` is a model of ZFC built inside Lean, so Badiou's claim is a
theorem there. It is also why, in `BookV/Change.lean` and `BookV/Event.lean`,
the site cannot literally be `A ∈ A`: we represent it by a designated element
`s : A` that plays the role of `A` among its own elements.
-/

namespace LogicsOfWorlds

namespace BookV

/-- **No multiple is a site in the ontological sense** (p. 391): in ZF, with
foundation, `A ∉ A`. -/
theorem no_site (A : ZFSet) : A ∉ A := ZFSet.mem_irrefl A

/-- The matheme of the event in *Being and Event* (Meditation 17),
`e = {x ∈ X} ∪ {e}`, has no solution among the sets of ZF either: any `e`
that belongs to itself is excluded. -/
theorem no_evental_multiple (X : ZFSet) : ¬ ∃ e : ZFSet, e = insert e X :=
  fun ⟨e, he⟩ => by
    have h := ZFSet.mem_insert e X
    rw [← he] at h
    exact no_site e h

/-- "The laws of being immediately close up again on what tries to except
itself from them" (p. 391). The only way to make `A` appear among its own
elements is to pass to the new multiple `A ∪ {A}`, which is never `A`: the
site cannot be *stabilized* as the multiple it was. -/
theorem site_not_stable (A : ZFSet) : insert A A ≠ A :=
  fun h => by
    have hA := ZFSet.mem_insert A A
    rw [h] at hA
    exact no_site A hA

/-- Nor does the new multiple `A ∪ {A}` belong to itself: the exception does
not propagate. -/
theorem site_successor_not_site (A : ZFSet) : insert A A ∉ insert A A :=
  no_site _

end BookV

end LogicsOfWorlds
