import LogicsOfWorlds.WorldTranslation
import LogicsOfWorlds.BookI.Resurrection

/-!
# The circulation of a truth, and what it sees of the other world (LoW pp. 66–67, 76)

`Resurrection.lean` carries *points* from an old world to a new one along a translation
`g : T₂ → T₁` of the rules of appearing (`carry g x = x ∘ g`), and finds that whether the
carried point can be *treated* there depends on the new logic alone.
`WorldTranslation.lean` carries *statements* the other way, from the objects of the new
world to the old one (`Appearing.translate`), and finds that geometric statements keep
their value exactly while positive ones keep at least their value.

This file puts the two together. A truth is a point, and a point *decides* each degree
of the world: it affirms it or it does not (p. 438). So the natural question about a
truth that has travelled is: what does it decide about the objects of the world it has
arrived in? The answer is the standard one for the inverse image of a locale map, "the
stalk of the inverse image at a point is the stalk at its image", and here it holds on
the nose.

## Results

1. **The stalk** (`Stalk`). What a point `y` sees of an object `(A, Id)`: the elements that
   exist at `y` (it affirms `E a`), up to identity at `y` (it affirms `Id(a, b)`).
   `stalk_translate`: what the old truth `x` sees of the *translated* object is exactly
   what the *carried* truth sees of the new object. The two quotients are the same set,
   by definition.
2. **Geometric statements** (`stalk_geom`): the carried truth affirms the value of a
   geometric statement about the new object iff the old truth affirms the value of its
   translation. The truth decides the same things on both sides of the translation.
3. **Positive statements** (`stalk_pos`): one direction. What the carried truth affirms
   of a positive statement, the old truth affirms of its translation.
4. **The invariants travel, the present does not**
   (`invariants_travel_but_not_the_present`): along the translation of the two-place
   world into a three-place world, the carried truth decides geometric statements as in
   (2) about *every* object of the three-place world, and yet no body there treats it
   (`Resurrection.no_resurrection_into_three_places`). What is invariant (the
   conjunctions, unions and existences of predicates that a truth affirms) crosses
   every change of world. What is not invariant is the *present*: that a body can treat
   the truth, which asks for non-maximal degrees to be bounded below a coatom, a
   negative condition (`resurrects_iff_coatom`).

## How this reads Badiou

Badiou says that "resurrection brings to light the egalitarian invariants of every
sequence" (p. 76), and that the idea of "subjective invariants (constituted here by the
conjunction of four predicates: equality, confidence, will and terror)" does not
contradict the discontinuity of modes (p. 521). We read an invariant as a statement
built from predicates by conjunction, union and existence, which is the geometric
fragment. This is a reading: the text gives no formal definition of an invariant. With
it, the answer to the dilemma of p. 66 has two halves: every invariant crosses every
translation (`stalk_geom`), and whether the truth is present again is a different
matter, decided by the new logic (`invariants_travel_but_not_the_present`).
-/

universe u

open TopologicalSpace

namespace LogicsOfWorlds

namespace BookI

namespace TranslationPoints

open Resurrection

section Stalks

variable {T : Type*} [Order.Frame T] {A : Type*}

/-- The elements that exist at the point `y`, identified when `y` affirms their identity. -/
def stalkSetoid (W : Appearing T A) (y : BookVI.Point T) : Setoid {a : A // y.φ (W.E a)} where
  r a b := y.φ (W.Id a.val b.val)
  iseqv :=
    { refl := fun a => a.property
      symm := fun {a b} h => by rw [W.symm]; exact h
      trans := fun {a b c} hab hbc =>
        y.mono (W.trans a.val b.val c.val) ((y.map_inf _ _).mpr ⟨hab, hbc⟩) }

/-- **What a point sees of an object**: the stalk of `(A, Id)` at `y`. -/
def Stalk (W : Appearing T A) (y : BookVI.Point T) : Type _ :=
  Quotient (stalkSetoid W y)

end Stalks

section Transfer

variable {T₂ T₁ : Type u} [Order.Frame T₂] [Order.Frame T₁] {A : Type u} {Rel : ℕ → Type}
  (W : Appearing T₂ A) (g : FrameHom T₂ T₁) (x : BookVI.Point T₁)

/-- **The stalk lemma.** The old truth `x`, looking at the translated object, sees exactly
what the carried truth sees of the new object. -/
theorem stalk_translate : Stalk (W.translate g) x = Stalk W (carry g x) := rfl

/-- Two elements are identified at the carried truth iff they are identified, in the
translated object, at the old truth. -/
theorem identified_iff (a b : A) :
    (carry g x).φ (W.Id a b) ↔ x.φ ((W.translate g).Id a b) := Iff.rfl

variable (ρ : ∀ m, Rel m → (Fin m → A) → T₂)

/-- **A truth decides the same geometric statements on both sides.** The carried truth
affirms the value of a geometric statement about the new object iff the old truth
affirms the value of the translated statement about the translated object. -/
theorem stalk_geom {n : ℕ} (φ : Formula Rel n) (hφ : φ.IsGeom) (w : Fin n → A) :
    (carry g x).φ (W.evalR ρ φ w) ↔
      x.φ ((W.translate g).evalR (Appearing.translateRho g ρ) φ w) := by
  rw [Appearing.evalR_translate_of_geom W g ρ φ hφ w]
  exact Iff.rfl

/-- **Positive statements, one way.** What the carried truth affirms of a positive
statement about the new object, the old truth affirms of its translation. -/
theorem stalk_pos {n : ℕ} (φ : Formula Rel n) (hφ : φ.IsPos) (w : Fin n → A) :
    (carry g x).φ (W.evalR ρ φ w) →
      x.φ ((W.translate g).evalR (Appearing.translateRho g ρ) φ w) := fun h =>
  x.mono (Appearing.le_evalR_translate_of_pos W g ρ φ hφ w) h

end Transfer

/-! ## The two-place world and the three-place world -/

/-- **The invariants travel, the present does not.** The old two-place truth (the place
`true`) is carried into the three-place world. For *every* object `W` of the three-place
world and every geometric statement about it, the carried truth decides it exactly as the
old truth decides its translation. And yet no body of the three-place world treats the
carried truth: a change of the rules of appearing has suspended the *consequences* of the
truth (the claim of p. 66 fails), though none of its *invariants* is lost. -/
theorem invariants_travel_but_not_the_present {A : Type} {Rel : ℕ → Type}
    (W : Appearing (Opens (Fin 3)) A) (ρ : ∀ m, Rel m → (Fin m → A) → Opens (Fin 3)) :
    (∀ {n : ℕ} (φ : Formula Rel n), φ.IsGeom → ∀ w : Fin n → A,
        (carry (Opens.comap inclusion) (placePoint (true : Bool))).φ (W.evalR ρ φ w) ↔
          (placePoint (true : Bool)).φ ((W.translate (Opens.comap inclusion)).evalR
            (Appearing.translateRho (Opens.comap inclusion) ρ) φ w)) ∧
      ¬ Resurrects (Opens.comap inclusion) (placePoint (true : Bool)) :=
  ⟨fun φ hφ w => stalk_geom W (Opens.comap inclusion) (placePoint (true : Bool)) ρ φ hφ w,
    no_resurrection_into_three_places.2⟩

end TranslationPoints

end BookI

end LogicsOfWorlds
