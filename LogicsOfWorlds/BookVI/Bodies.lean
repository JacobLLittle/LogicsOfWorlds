import LogicsOfWorlds.BookVI.Points
import LogicsOfWorlds.Body

/-!
# Book VI meets Book VII: bodies treat actual points

`Body.lean` (Book VII) uses only the properties of a point that Book VII
needs (`Appearing.PointLike`: monotone, `φ(M) = 1`). This file plugs in the
points of Book VI: every point is point-like, distinct points stay distinct,
and Badiou's first condition for a subjectivizable body, "the world must not
be atonic" (p. 474), is a theorem: in an atonic world no body treats any
point.
-/

namespace LogicsOfWorlds

namespace BookVI

variable {T : Type*} [Order.Frame T]

/-- A Book VI point, seen with only the properties Book VII uses. -/
def Point.toPointLike (x : Point T) : Appearing.PointLike T :=
  ⟨x.φ, fun _ _ h => x.mono h, x.top⟩

theorem Point.toPointLike_injective : Function.Injective (Point.toPointLike (T := T)) := by
  intro x y h
  ext p
  have := congrArg (fun P : Appearing.PointLike T => P.φ p) h
  exact Iff.of_eq this

/-- **"The world must not be atonic"** (p. 474): in a world without points,
no body treats any point, so no organ and no subjectivizable body exist. -/
theorem no_treatment_of_atonic [IsEmpty (Point T)] {A : Type*} (W : Appearing T A) (ε : A) :
    ¬ ∃ x : Point T, W.TreatsPoint ε x.toPointLike :=
  fun ⟨x, _⟩ => isEmptyElim x

end BookVI

end LogicsOfWorlds
