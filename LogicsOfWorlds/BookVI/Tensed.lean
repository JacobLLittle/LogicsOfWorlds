import LogicsOfWorlds.BookVI.Points
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Book VI: tensed worlds do exist, but not where Badiou looks for them

`BookVI/Points.lean` shows that no finite and no classical (Boolean)
transcendental is tensed, so Badiou's example `P(E)` fails. This file shows
that tensed worlds nevertheless exist in abundance: **every infinite complete
chain of degrees is tensed**. For example the real interval `[0, 1]`, the
most natural "scale of intensities", has as many points as degrees.

The points are the thresholds: for each degree `a < M`, "is the intensity
strictly above `a`?" is a point.
-/

namespace LogicsOfWorlds

namespace BookVI

variable {L : Type*} [CompleteLinearOrder L]

/-- In a chain of degrees, each `a < M` gives the point "strictly above
`a`". -/
def threshold (a : {a : L // a ≠ ⊤}) : Point L where
  φ p := a.1 < p
  map_inf _ _ := lt_min_iff
  map_sSup _ := lt_sSup_iff
  surj := ⟨⟨⊤, lt_top_iff_ne_top.mpr a.2⟩, ⟨⊥, not_lt_bot⟩⟩

theorem threshold_injective : Function.Injective (threshold (L := L)) := by
  intro a b h
  have key : ∀ p, a.1 < p ↔ b.1 < p := fun p => by
    have := congrArg (fun x : Point L => x.φ p) h
    exact Iff.of_eq this
  apply Subtype.ext
  rcases lt_trichotomy a.1 b.1 with hab | hab | hab
  · exact absurd ((key b.1).mp hab) (lt_irrefl _)
  · exact hab
  · exact absurd ((key a.1).mpr hab) (lt_irrefl _)

/-- **Every infinite complete chain is tensed.** -/
theorem tensed_of_infinite_chain [Infinite L] : IsTensed L := by
  apply le_antisymm card_points_le
  calc Cardinal.mk L = Cardinal.mk ({⊤}ᶜ : Set L) := by
        rw [Cardinal.mk_compl_of_infinite]
        rw [Cardinal.mk_singleton]
        exact Cardinal.one_lt_aleph0.trans_le (Cardinal.infinite_iff.mp inferInstance)
    _ = Cardinal.mk {a : L // a ≠ ⊤} := rfl
    _ ≤ Cardinal.mk (Point L) := Cardinal.mk_le_of_injective threshold_injective

end BookVI

end LogicsOfWorlds
