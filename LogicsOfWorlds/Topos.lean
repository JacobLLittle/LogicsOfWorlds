import LogicsOfWorlds.Relation

/-!
# "A world … is a Grothendieck topos" (p. 295)

Badiou closes the scholium with: "A world, as a site of being-there, is a
Grothendieck topos." The natural precise reading is that the category whose
objects are his objects `(A, Id)` (materialist `T`-sets) and whose morphisms
are his relations (Book IV) is a Grothendieck topos.

As defined, it is not. Every topos has an initial object. We show that in
Badiou's category, for every object `I` there is an object `B` with two
*distinct* relations `I → B`, so no object is initial. This holds for every
transcendental `T`.

The obstruction is again the element/atom conflation. Every object has an
inexistent element, relations must send inexistents to inexistents, and an
object may have several inexistents that appearing cannot tell apart. Adding
one extra inexistent to the target gives a second relation.

The repair, as in `Sheaf.lean`, is to identify elements prescribing the same
atom; see the paper for discussion.

**AUDIT NOTE** (`paper/notes/audit.md`, §2.2). The text of p. 295 speaks of
"the category of all the sheaves that go from the transcendental T towards
all the objects", not of objects and relations. On that wording, with the
sheaf of atoms in place of `F_A`, the claim is true (`Repair.lean`,
`Completion.lean`). This file refutes only the objects-and-relations reading.
-/

universe u

namespace LogicsOfWorlds

variable {T : Type*} [Order.Frame T]

namespace Appearing

variable {A : Type*} (W : Appearing T A)

/-- `W` with one extra inexistent point `none`. -/
def withInexistent : Appearing T (Option A) where
  Id
    | some x, some y => W.Id x y
    | _, _ => ⊥
  symm
    | some x, some y => W.symm x y
    | some _, none => rfl
    | none, some _ => rfl
    | none, none => rfl
  trans
    | some x, some y, some z => W.trans x y z
    | some _, some _, none => inf_le_right
    | some _, none, _ => by simp
    | none, _, _ => by simp

@[simp] theorem withInexistent_some (x y : A) :
    W.withInexistent.Id (some x) (some y) = W.Id x y := rfl
@[simp] theorem withInexistent_none_left (y : Option A) :
    W.withInexistent.Id none y = ⊥ := by cases y <;> rfl
@[simp] theorem withInexistent_none_right (x : Option A) :
    W.withInexistent.Id x none = ⊥ := by cases x <;> rfl

theorem withInexistent_materialist (hM : W.Materialist) :
    W.withInexistent.Materialist := by
  intro α hα
  -- `α` restricted to `A` is an atom of `W`.
  have hres : W.IsAtom (fun x => α (some x)) :=
    ⟨fun x y => hα.ax1 (some x) (some y), fun x y => hα.ax2 (some x) (some y)⟩
  obtain ⟨a, ha⟩ := hM _ hres
  refine ⟨some a, funext fun y => ?_⟩
  cases y with
  | none =>
    have := hα.ax2 none none
    simp only [withInexistent_none_left, inf_idem, le_bot_iff] at this
    simp [atomOf, this]
  | some y => exact congrFun ha y

end Appearing

namespace Relation

variable {A B : Type*} {WA : Appearing T A}

/-- The inclusion `A → A + {∗}` is a relation. -/
def incl : Relation WA WA.withInexistent where
  toFun := some
  map_E _ := rfl
  map_loc a b p h := by
    funext y
    cases y with
    | none => simp [Appearing.atomOf, Appearing.loc]
    | some y => exact congrFun h y

open Classical in
/-- The inclusion, but sending one chosen inexistent `z` to the new point. -/
noncomputable def inclMove (z : A) (hz : WA.E z = ⊥) : Relation WA WA.withInexistent where
  toFun x := if x = z then none else some x
  map_E x := by
    by_cases hx : x = z
    · rw [if_pos hx, hx, hz]; rfl
    · rw [if_neg hx]; rfl
  map_loc a b p h := by
    -- Sending `z` to `none` does not change the atom prescribed.
    have key : ∀ x, (WA.withInexistent).atomOf (if x = z then none else some x) =
        (WA.withInexistent).atomOf (some x) := by
      intro x
      by_cases hx : x = z
      · rw [if_pos hx]
        subst hx
        funext y
        have hle : ∀ y, WA.Id x y = ⊥ := fun y =>
          le_bot_iff.mp (hz ▸ WA.Id_le_E_left x y)
        cases y <;> simp [Appearing.atomOf, hle]
      · rw [if_neg hx]
    have hi := (incl (WA := WA)).map_loc a b p h
    unfold Appearing.Realizes Appearing.loc at hi ⊢
    simp only [incl] at hi
    rw [key b, key a]
    exact hi

end Relation

/-- **No object is initial.** For every object `(A, Id)` of any world there is
an object with two distinct relations out of `A`. Hence the category of
Badiou's objects and relations has no initial object, and is not a topos. -/
theorem no_initial_object {A : Type u} (W : Appearing T A) (hM : W.Materialist) :
    ∃ (B : Type u) (WB : Appearing T B), WB.Materialist ∧
      ∃ ρ₁ ρ₂ : Relation W WB, ρ₁.toFun ≠ ρ₂.toFun := by
  obtain ⟨z, hz⟩ := W.exists_inexistent hM
  refine ⟨_, W.withInexistent, W.withInexistent_materialist hM,
    Relation.incl, Relation.inclMove z hz, fun h => ?_⟩
  have := congrFun h z
  simp [Relation.incl, Relation.inclMove] at this

end LogicsOfWorlds
