import LogicsOfWorlds.WorldTopos
import LogicsOfWorlds.Audit

/-!
# With or without the postulate, the same topos (note, p. 548)

In the notes, Badiou answers an objection to the postulate of materialism.
The Kronecker indexing of a pure set `A` (identity is equality, over
`{0, 1}`) is not materialist, because nothing prescribes the null atom. His
reply (pp. 546–547) replaces `A` by its "canonical classical exposition"
`A* = {∅} ∪ {{x} | x ∈ A}`. `Audit.lean` checks both the objection and the
reply. The note ends:

> "The more arcane aspects of this affair involve the existence of an
> isomorphism between the universe (the topos, in effect) of sets indexed
> with no regard for the postulate of materialism and the universe (the
> topos) of the sets indexed with the postulate of materialism. The clue to
> this isomorphism is contained in the above tactic." (p. 548)

This file proves the note.

* `IndexedSet T`: sets indexed on `T` with no regard for the postulate. A
  morphism is a morphism of their sheaves of atoms. (Badiou's relations
  cannot serve here: P.8 needs the postulate, `Relation.P8`. For `Ω`-sets,
  morphisms of atom sheaves amount to Fourman and Scott's functional
  relations.)
* `IndexedSet.equivSheaf`, `IndexedSet.isGrothendieckTopos`: this universe is
  the topos of sheaves on `T`.
* `World.equivIndexed`: **forgetting the postulate is an equivalence of
  categories** `World T ≌ IndexedSet T`. This is the "isomorphism" of
  p. 548, in the right categorical sense (an equivalence, not an
  isomorphism of categories: the two universes do not have the same
  objects, but every indexed set is isomorphic to a materialist one).
* `IndexedSet.withInexistentIso`: adding one inexistent element to any
  indexed set gives an isomorphic object of the topos.
* `IndexedSet.kroneckerIso`: Badiou's tactic is exactly such an addition
  (`star_eq_withInexistent`: `A*` is `A` plus the inexistent `∅`), so `A`
  and `A*` are isomorphic in the topos, while `A*` satisfies even the strict
  postulate (`Audit.Kronecker.star_strict`). The tactic changes the
  presentation, not the object.
-/

universe u

open CategoryTheory Opposite

namespace LogicsOfWorlds

variable {T : Type u} [Order.Frame T]

/-- **Sets indexed on `T` with no regard for the postulate of materialism**
(p. 548): a multiple with a function of appearing, and nothing more. -/
structure IndexedSet (T : Type u) [Order.Frame T] : Type (u + 1) where
  /-- The underlying multiple. -/
  carrier : Type u
  /-- The function of appearing `Id : A × A → T`. -/
  app : Appearing T carrier

namespace IndexedSet

/-- Indexed sets as a category: a morphism is a morphism of the sheaves of
atoms. -/
instance category : Category (IndexedSet T) where
  Hom X Y := X.app.atomSheaf ⟶ Y.app.atomSheaf
  id X := 𝟙 X.app.atomSheaf
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- The sheaf of atoms, as a functor on indexed sets. -/
def toSheaf : IndexedSet T ⥤ Sheaf (frameTopology T) (Type u) where
  obj X := X.app.atomSheaf
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (toSheaf (T := T)).Faithful where
  map_injective h := h

instance : (toSheaf (T := T)).Full where
  map_surjective f := ⟨f, rfl⟩

instance : (toSheaf (T := T)).EssSurj where
  mem_essImage G := ⟨⟨(FrameSheaf.ofSheaf G).Elt, (FrameSheaf.ofSheaf G).toAppearing⟩,
    ⟨(FrameSheaf.sheafIso G).symm⟩⟩

instance : (toSheaf (T := T)).IsEquivalence where

/-- **The universe of indexed sets is the topos of sheaves on `T`.** -/
noncomputable def equivSheaf : IndexedSet T ≌ Sheaf (frameTopology T) (Type u) :=
  toSheaf.asEquivalence

theorem isGrothendieckTopos : IsGrothendieckTopos (IndexedSet T) :=
  ⟨T, inferInstance, frameTopology T, ⟨equivSheaf⟩⟩

/-- An isomorphism of sheaves of atoms is an isomorphism of indexed sets. -/
def isoOfSheafIso {X Y : IndexedSet T} (e : X.app.atomSheaf ≅ Y.app.atomSheaf) : X ≅ Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

end IndexedSet

/-! ## Forgetting the postulate -/

namespace World

/-- **Forgetting the postulate.** A materialist object is in particular an
indexed set, and a relation induces a morphism of atom sheaves. -/
noncomputable def toIndexed : World T ⥤ IndexedSet T where
  obj X := ⟨X.carrier, X.app⟩
  map f := World.toSheaf.map f
  map_id X := World.toSheaf.map_id X
  map_comp f g := World.toSheaf.map_comp f g

instance : (toIndexed (T := T)).Faithful where
  map_injective h := World.toSheaf.map_injective h

instance : (toIndexed (T := T)).Full where
  map_surjective f := World.toSheaf.map_surjective f

/-- Every indexed set is isomorphic, in the topos, to a materialist object. -/
instance : (toIndexed (T := T)).EssSurj where
  mem_essImage X := ⟨ofSheaf X.app.atomSheaf,
    ⟨IndexedSet.isoOfSheafIso (ofSheafIso X.app.atomSheaf)⟩⟩

instance : (toIndexed (T := T)).IsEquivalence where

/-- **The equivalence of p. 548**: the universe of sets indexed with the
postulate of materialism (and Badiou's relations, up to atoms) is equivalent
to the universe of sets indexed with no regard for it. -/
noncomputable def equivIndexed : World T ≌ IndexedSet T :=
  toIndexed.asEquivalence

end World

/-! ## Adding an inexistent changes nothing in the topos -/

namespace Appearing

variable {A : Type u} (W : Appearing T A)

/-- An atom of `W` with an extra inexistent gives the added point degree `µ`. -/
theorem withInexistent_none_eq_bot {α : Option A → T} (hα : W.withInexistent.IsAtom α) :
    α none = ⊥ := by
  have h := hα.ax2 none none
  simpa using h

/-- The atoms of `W` with an extra inexistent are the atoms of `W`: restrict
to `A`, or extend by `µ`. -/
def withInexistentSecEquiv (p : T) : W.withInexistent.Sec p ≃ W.Sec p where
  toFun α := ⟨α.val ∘ some,
    ⟨fun x y => α.property.1.ax1 (some x) (some y),
      fun x y => α.property.1.ax2 (some x) (some y)⟩, by
    have h := α.property.2
    simp only [extent, iSup_option, W.withInexistent_none_eq_bot α.property.1,
      bot_sup_eq] at h
    exact h⟩
  invFun β := ⟨fun o => o.elim ⊥ β.val,
    ⟨fun x y => by
      rcases x with _ | x <;> rcases y with _ | y
      · simp
      · simp
      · simp
      · exact β.property.1.ax1 x y,
     fun x y => by
      rcases x with _ | x <;> rcases y with _ | y
      · simp
      · simp
      · simp
      · exact β.property.1.ax2 x y⟩, by
    change (⨆ o, Option.elim o ⊥ β.val) = p
    rw [iSup_option]
    simp only [Option.elim_none, Option.elim_some, bot_sup_eq]
    exact β.property.2⟩
  left_inv α := Subtype.ext (funext fun o => by
    cases o with
    | none => exact (W.withInexistent_none_eq_bot α.property.1).symm
    | some _ => rfl)
  right_inv _ := rfl

end Appearing

namespace IndexedSet

/-- **Adding one inexistent element gives an isomorphic object of the
topos**, whatever the indexed set. -/
noncomputable def withInexistentIso (X : IndexedSet T) :
    (⟨Option X.carrier, X.app.withInexistent⟩ : IndexedSet T) ≅ X :=
  isoOfSheafIso (ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun p => (X.app.withInexistentSecEquiv p.unop).toIso)
    (fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))

/-! ## Badiou's tactic (pp. 546–548) -/

/-- Two functions of appearing on the same multiple with the same values are
equal. -/
theorem _root_.LogicsOfWorlds.Appearing.ext_Id {A : Type*} {W W' : Appearing T A}
    (h : ∀ x y, W.Id x y = W'.Id x y) : W = W' := by
  cases W
  cases W'
  congr 1
  funext x y
  exact h x y

/-- Badiou's `A* = {∅} ∪ {{x} | x ∈ A}` (modelled as in `Audit.lean`, with
`none` for `∅`) is the Kronecker indexing of `A` with one inexistent
added. -/
theorem star_eq_withInexistent (A : Type) :
    BookV.Discrete.obj (fun o : Option A => o.isSome) =
      (BookV.Discrete.obj (fun _ : A => True)).withInexistent :=
  Appearing.ext_Id fun x y => by
    rcases x with _ | x <;> rcases y with _ | y <;> simp [BookV.Discrete.obj]

/-- **"The clue to this isomorphism is contained in the above tactic"**
(p. 548). In the topos of indexed sets, a pure set with its Kronecker
indexing, which is not materialist, is isomorphic to Badiou's `A*`, which is
(even strictly). -/
noncomputable def kroneckerIso (A : Type) :
    (⟨A, BookV.Discrete.obj (fun _ : A => True)⟩ : IndexedSet Prop) ≅
      ⟨Option A, BookV.Discrete.obj (fun o : Option A => o.isSome)⟩ :=
  (withInexistentIso ⟨A, BookV.Discrete.obj (fun _ : A => True)⟩).symm ≪≫
    eqToIso (congrArg (IndexedSet.mk (Option A)) (star_eq_withInexistent A).symm)

/-- The two sides of `kroneckerIso`: the first fails the postulate, the
second satisfies its strict form. -/
theorem kronecker_star (A : Type) :
    ¬ (BookV.Discrete.obj (fun _ : A => True)).Materialist ∧
      (BookV.Discrete.obj (fun o : Option A => o.isSome)).StrictMaterialist :=
  ⟨Audit.Kronecker.kronecker_not_materialist A, Audit.Kronecker.star_strict A⟩

end IndexedSet

end LogicsOfWorlds
