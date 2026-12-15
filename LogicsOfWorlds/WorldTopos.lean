import LogicsOfWorlds.FrameSite
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Topos.Sheaf

/-!
# A world is a Grothendieck topos

Badiou closes the scholium of Book III with:

> "Therefore, considering the world as a whole, we have the category of all
> the sheaves that go from the transcendental T towards all the objects of
> type (A, Id), which are there in this world. [...] This structure is called
> the 'Grothendieck topos'. A world, as a site of being-there, is a
> Grothendieck topos." (p. 295)

`Topos.lean` shows the claim is false for the category Badiou actually
defines (objects and relations, Book IV): it has no initial object
(Finding 11). `Repair.lean` and `Completion.lean` prove, in elementary form,
the pieces of the repaired claim. This file assembles them into a single
statement in Mathlib's language of categories and sheaves.

* `World T`: Badiou's objects (materialist `T`-sets), with his relations
  identified when they agree up to atoms.
* `World.toSheaf`: the repaired transcendental functor, sending an object to
  its sheaf of atoms on the site `(T, frameTopology T)`.
* `World.equivSheaf`: **this functor is an equivalence of categories**
  `World T ≌ Sheaf (frameTopology T) (Type u)`.
* `world_isGrothendieckTopos`: hence `World T` is a Grothendieck topos, and
  by `frameTopology_eq_canonical` the site is the transcendental with its
  canonical topology (`world_equiv_canonical`). In particular the world has
  an initial object (`World.isInitialPt`) and a subobject classifier
  (`World.hasSubobjectClassifier`).
* `atomSheaves_isGrothendieckTopos`: Badiou's own wording, "the category of
  all the sheaves that go from the transcendental T towards all the objects",
  read as the full subcategory of sheaves of atoms of objects, is a
  Grothendieck topos (it is all of `Sh(T)`).
* `StrictWorld.isGrothendieckTopos`: under the *strict* reading of the
  postulate (`Strict.lean`), Badiou's category **exactly as he defines it**
  (relations as functions, no identification) is a Grothendieck topos.
* `LitWorld.not_isGrothendieckTopos`: under the existence reading, the
  category exactly as he defines it is **not** a Grothendieck topos, for any
  transcendental.

So p. 295 is true under one reading of the postulate of materialism and false
under the other, and true for both once relations are taken up to atoms.
-/

universe u

open CategoryTheory Opposite Limits

namespace LogicsOfWorlds

variable {T : Type u} [Order.Frame T]

/-! ## The sheaf of atoms as a Mathlib sheaf -/

namespace Appearing

variable {A : Type u} (W : Appearing T A)

/-- The atoms of `(A, Id)` as an elementary sheaf. (`Sheaf.lean` proves the
sheaf condition for territories given as sets; this is the same argument for
indexed families.) No postulate is needed. -/
def atomFrameSheaf : FrameSheaf T where
  F p := ↥(W.Sec p)
  res {_ q} h α := ⟨res α.val q, W.res_mem α.property h⟩
  res_refl α := Subtype.ext (W.res_self α.property)
  res_res {_ q r} _ hrq α := Subtype.ext (by
    change res (res α.val q) r = res α.val r
    rw [res_res, inf_eq_right.mpr hrq])
  ext {p _} r _ hsup s s' h := Subtype.ext (funext fun x => by
    have key : ∀ t : ↥(W.Sec p), t.val x = ⨆ i, t.val x ⊓ r i := fun t => by
      rw [← inf_iSup_eq, hsup]
      exact (inf_eq_left.mpr ((le_extent t.val x).trans t.property.2.le)).symm
    rw [key s, key s']
    exact iSup_congr fun i => congrFun (congrArg Subtype.val (h i)) x)
  glue {_} r s hs := by
    have hle : ∀ i x, (s i).val x ≤ r i := fun i x => (le_extent _ x).trans (s i).property.2.le
    -- The matching condition, pointwise: `s_i(x) ∩ r_j = s_j(x) ∩ r_i`.
    have hm : ∀ i j x, (s i).val x ⊓ r j = (s j).val x ⊓ r i := fun i j x => by
      have h := congrFun (congrArg Subtype.val (hs i j)) x
      change (s i).val x ⊓ (r i ⊓ r j) = (s j).val x ⊓ (r i ⊓ r j) at h
      calc (s i).val x ⊓ r j = (s i).val x ⊓ (r i ⊓ r j) := by
            rw [← inf_assoc, inf_eq_left.mpr (hle i x)]
        _ = (s j).val x ⊓ (r i ⊓ r j) := h
        _ = (s j).val x ⊓ r i := by
            rw [inf_comm (r i) (r j), ← inf_assoc, inf_eq_left.mpr (hle j x)]
    -- The gluing is the pointwise envelope.
    let g : A → T := fun x => ⨆ i, (s i).val x
    have hres : ∀ i, res g (r i) = (s i).val := fun i => funext fun x => by
      change (⨆ j, (s j).val x) ⊓ r i = (s i).val x
      rw [iSup_inf_eq]
      apply le_antisymm
      · exact iSup_le fun j => (hm j i x).le.trans inf_le_left
      · exact le_iSup_of_le i (le_inf le_rfl (hle i x))
    have hatom : W.IsAtom g := by
      refine ⟨fun x y => ?_, fun x y => ?_⟩
      · change (⨆ i, (s i).val x) ⊓ W.Id x y ≤ ⨆ i, (s i).val y
        rw [iSup_inf_eq]
        exact iSup_mono fun i => (s i).property.1.ax1 x y
      · change (⨆ i, (s i).val x) ⊓ (⨆ j, (s j).val y) ≤ W.Id x y
        rw [iSup_inf_eq]
        refine iSup_le fun i => ?_
        rw [inf_iSup_eq]
        refine iSup_le fun j => ?_
        calc (s i).val x ⊓ (s j).val y ≤ ((s i).val x ⊓ r j) ⊓ (s j).val y :=
              le_inf (le_inf inf_le_left (inf_le_right.trans (hle j y))) inf_le_right
          _ = ((s j).val x ⊓ r i) ⊓ (s j).val y := by rw [hm i j x]
          _ ≤ (s j).val x ⊓ (s j).val y := inf_le_inf_right _ inf_le_left
          _ ≤ W.Id x y := (s j).property.1.ax2 x y
    have hext : extent g = ⨆ i, r i := by
      change (⨆ x, ⨆ i, (s i).val x) = ⨆ i, r i
      rw [iSup_comm]
      exact iSup_congr fun i => (s i).property.2
    exact ⟨⟨g, hatom, hext⟩, fun i => Subtype.ext (hres i)⟩

/-- **The sheaf of atoms** of `(A, Id)`, as an object of Mathlib's category of
sheaves of sets on the site `(T, frameTopology T)`. -/
def atomSheaf : Sheaf (frameTopology T) (Type u) := W.atomFrameSheaf.toSheaf

end Appearing

/-! ## Morphisms of sheaves of atoms -/

namespace AtomMap

open Appearing (res extent le_extent)

variable {A B : Type u} {WA : Appearing T A} {WB : Appearing T B}

/-- Two morphisms of atom sheaves are equal when they agree on every atom. -/
theorem sheafHom_ext {η η' : WA.atomSheaf ⟶ WB.atomSheaf}
    (h : ∀ p (α : WA.atomSheaf.obj.obj p), (η.hom.app p α).val = (η'.hom.app p α).val) :
    η = η' :=
  Sheaf.hom_ext (NatTrans.ext (funext fun p =>
    ConcreteCategory.hom_ext _ _ fun α => Subtype.ext (h p α)))

/-- An `AtomMap` (`Repair.lean`) is a morphism of Mathlib sheaves. -/
def toSheafHom (φ : AtomMap WA WB) : WA.atomSheaf ⟶ WB.atomSheaf :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun α =>
        ⟨φ.map α.val, φ.map_atom _ α.property.1,
          (φ.map_extent _ α.property.1).trans α.property.2⟩
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun α =>
        Subtype.ext (φ.map_res _ α.property.1 _) }

/-- The value of a morphism of atom sheaves on an atom does not depend on how
its degree is written. -/
theorem app_val_congr (η : WA.atomSheaf ⟶ WB.atomSheaf) {p p' : T} (hp : p = p')
    {α α' : A → T} (hα : α = α') (h : α ∈ WA.Sec p) (h' : α' ∈ WA.Sec p') :
    (η.hom.app (op p) ⟨α, h⟩).val = (η.hom.app (op p') ⟨α', h'⟩).val := by
  subst hp hα
  rfl

open Classical in
/-- A morphism of Mathlib sheaves of atoms, read as an `AtomMap`. -/
noncomputable def ofSheafHom (η : WA.atomSheaf ⟶ WB.atomSheaf) : AtomMap WA WB where
  map α := if h : WA.IsAtom α then (η.hom.app (op (extent α)) ⟨α, h, rfl⟩).val
    else fun _ => ⊥
  map_atom α hα := by
    rw [dite_eq_left hα]
    exact (η.hom.app _ _).property.1
  map_extent α hα := by
    rw [dite_eq_left hα]
    exact (η.hom.app _ _).property.2
  map_res α hα q := by
    -- Restricting to `q` is restricting to `r = extent α ∩ q`, where naturality applies.
    have hαr : res α q = res α (extent α ⊓ q) := funext fun x => by
      change α x ⊓ q = α x ⊓ (extent α ⊓ q)
      rw [← inf_assoc, inf_eq_left.mpr (le_extent α x)]
    have hmem : res α (extent α ⊓ q) ∈ WA.Sec (extent α ⊓ q) :=
      WA.res_mem ⟨hα, rfl⟩ inf_le_left
    have hatom : WA.IsAtom (res α q) := hαr ▸ hmem.1
    have hext : extent (res α q) = extent α ⊓ q := hαr ▸ hmem.2
    rw [dite_eq_left hatom, dite_eq_left hα]
    refine (app_val_congr η hext hαr _ hmem).trans ?_
    have hnat := congrArg Subtype.val (NatTrans.naturality_apply η.hom
      (homOfLE (inf_le_left : extent α ⊓ q ≤ extent α)).op
      (⟨α, hα, rfl⟩ : WA.atomSheaf.obj.obj (op (extent α))))
    refine hnat.trans (funext fun x => ?_)
    have hβ : (η.hom.app (op (extent α)) ⟨α, hα, rfl⟩).val x ≤ extent α :=
      (le_extent _ x).trans (η.hom.app _ _).property.2.le
    change _ ⊓ (extent α ⊓ q) = _ ⊓ q
    rw [← inf_assoc, inf_eq_left.mpr hβ]

theorem ofSheafHom_map (η : WA.atomSheaf ⟶ WB.atomSheaf) {p : T} {α : A → T}
    (hα : α ∈ WA.Sec p) : (ofSheafHom η).map α = (η.hom.app (op p) ⟨α, hα⟩).val := by
  dsimp only [ofSheafHom]
  rw [dite_eq_left hα.1]
  exact app_val_congr η hα.2 rfl _ _

end AtomMap

/-! ## Relations, up to atoms -/

namespace Relation

variable {A B C : Type u} {WA : Appearing T A} {WB : Appearing T B} {WC : Appearing T C}

/-- The identity relation. -/
def idRel (W : Appearing T A) : Relation W W where
  toFun a := a
  map_E _ := rfl
  map_loc _ _ _ h := h

theorem ext' {ρ σ : Relation WA WB} (h : ρ.toFun = σ.toFun) : ρ = σ := by
  cases ρ
  cases σ
  subst h
  rfl

/-- Agreement up to atoms is an equivalence relation on relations. -/
instance setoid : Setoid (Relation WA WB) where
  r := Relation.Equiv
  iseqv := ⟨fun _ _ => rfl, fun h a => (h a).symm, fun h h' a => (h a).trans (h' a)⟩

/-- Composition respects agreement up to atoms (this uses P.8 through
`atom_congr`, hence the postulate for the middle object). -/
theorem comp_equiv (hB : WB.Materialist) {ρ ρ' : Relation WA WB} {σ σ' : Relation WB WC}
    (hρ : ρ.Equiv ρ') (hσ : σ.Equiv σ') : (σ.comp ρ).Equiv (σ'.comp ρ') := fun a =>
  (σ.atom_congr hB (hρ a)).trans (hσ (ρ'.toFun a))

/-- The morphism of atom sheaves induced by a relation. -/
noncomputable def sheafHom (ρ : Relation WA WB) (hA : WA.Materialist) :
    WA.atomSheaf ⟶ WB.atomSheaf :=
  (ρ.toAtomMap hA).toSheafHom

theorem sheafHom_app_val (ρ : Relation WA WB) (hA : WA.Materialist) (p : Tᵒᵖ)
    (α : WA.atomSheaf.obj.obj p) : ((ρ.sheafHom hA).hom.app p α).val = ρ.atomFun α.val := rfl

theorem sheafHom_idRel (hA : WA.Materialist) : (idRel WA).sheafHom hA = 𝟙 _ :=
  AtomMap.sheafHom_ext fun _ α => by
    obtain ⟨a, ha⟩ := hA α.val α.property.1
    change (idRel WA).atomFun α.val = α.val
    rw [ha]
    exact (idRel WA).atomFun_atomOf hA a

theorem sheafHom_comp (hA : WA.Materialist) (hB : WB.Materialist) (ρ : Relation WA WB)
    (σ : Relation WB WC) : (σ.comp ρ).sheafHom hA = ρ.sheafHom hA ≫ σ.sheafHom hB :=
  AtomMap.sheafHom_ext fun _ α => ρ.toAtomMap_comp hA hB σ α.val α.property.1

/-- Equal induced morphisms means agreement up to atoms. -/
theorem equiv_of_sheafHom_eq (hA : WA.Materialist) {ρ σ : Relation WA WB}
    (h : ρ.sheafHom hA = σ.sheafHom hA) : ρ.Equiv σ := fun a => by
  have := congrArg (fun η : WA.atomSheaf ⟶ WB.atomSheaf =>
    (η.hom.app (op (WA.E a)) ⟨WA.atomOf a, WA.atomOf_mem_Sec a⟩).val) h
  change ρ.atomFun (WA.atomOf a) = σ.atomFun (WA.atomOf a) at this
  rwa [ρ.atomFun_atomOf hA, σ.atomFun_atomOf hA] at this

theorem sheafHom_eq_of_equiv (hA : WA.Materialist) {ρ σ : Relation WA WB} (h : ρ.Equiv σ) :
    ρ.sheafHom hA = σ.sheafHom hA :=
  AtomMap.sheafHom_ext fun _ α => atomFun_eq_of_equiv hA h _ α.property.1

/-- **Fullness**: every morphism of sheaves of atoms is induced by a relation. -/
theorem exists_sheafHom_eq (hA : WA.Materialist) (hB : WB.Materialist)
    (η : WA.atomSheaf ⟶ WB.atomSheaf) :
    ((AtomMap.ofSheafHom η).toRelation hB).sheafHom hA = η :=
  AtomMap.sheafHom_ext fun p α => by
    rw [sheafHom_app_val]
    change (((AtomMap.ofSheafHom η).toRelation hB).toAtomMap hA).map α.val = _
    rw [toAtomMap_toRelation hA hB _ α.val α.property.1, AtomMap.ofSheafHom_map η α.property]
    rfl

end Relation

/-! ## Every sheaf is the sheaf of atoms of an object -/

namespace FrameSheaf

/-- The comparison `F(p) ≃ Sec(p)` of `Completion.lean`, as an equivalence. -/
noncomputable def secEquiv (S : FrameSheaf T) (p : T) : S.F p ≃ S.toAppearing.Sec p :=
  Equiv.ofBijective (fun s => ⟨S.toSec p s, S.toSec_mem p s⟩)
    ⟨fun _ _ h => S.toSec_injective p (congrArg Subtype.val h), fun α => by
      obtain ⟨s, hs⟩ := S.toSec_surjective p α.val α.property
      exact ⟨s, Subtype.ext hs.symm⟩⟩

/-- A Mathlib sheaf `G` is isomorphic to the sheaf of atoms of its object. -/
noncomputable def sheafIso (G : Sheaf (frameTopology T) (Type u)) :
    G ≅ (ofSheaf G).toAppearing.atomSheaf :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun p => ((ofSheaf G).secEquiv p.unop).toIso)
    (fun f => ConcreteCategory.hom_ext _ _ fun s =>
      Subtype.ext ((ofSheaf G).toSec_res (leOfHom f.unop) s)))

/-- The object built from a sheaf satisfies even the **strict** postulate:
each atom is prescribed by exactly one section. -/
theorem strict (S : FrameSheaf T) : S.toAppearing.StrictMaterialist := by
  intro α hα
  obtain ⟨a, ha⟩ := S.materialist α hα
  refine ⟨a, ha, fun b hb => ?_⟩
  have hab : S.toAppearing.atomOf b = S.toAppearing.atomOf a := hb.symm.trans ha
  obtain ⟨p, s⟩ := a
  obtain ⟨q, t⟩ := b
  have hq : q = p := by
    have := congrArg Appearing.extent hab
    rwa [Appearing.extent_atomOf, Appearing.extent_atomOf, S.E_eq, S.E_eq] at this
  subst hq
  obtain rfl := S.toSec_injective q hab
  rfl

end FrameSheaf

/-! ## The world as a category -/

/-- **The objects of a world** (pp. 250, 295): sets indexed on the
transcendental `T` that satisfy the postulate of materialism. -/
structure World (T : Type u) [Order.Frame T] : Type (u + 1) where
  /-- The multiple `A` that underlies the object. -/
  carrier : Type u
  /-- The function of appearing `Id : A × A → T`. -/
  app : Appearing T carrier
  /-- The postulate of materialism: every atom is real. -/
  materialist : app.Materialist

namespace World

/-- **The world as a category**: Badiou's relations (Book IV), identified when
they agree up to atoms. -/
instance category : Category (World T) where
  Hom X Y := Quotient (Relation.setoid (WA := X.app) (WB := Y.app))
  id X := ⟦Relation.idRel X.app⟧
  comp {_ Y _} f g := Quotient.map₂ (fun ρ σ => Relation.comp σ ρ)
    (by intro _ _ hρ _ _ hσ; exact Relation.comp_equiv Y.materialist hρ hσ) f g
  id_comp f := Quotient.inductionOn f fun _ => rfl
  comp_id f := Quotient.inductionOn f fun _ => rfl
  assoc f g h := Quotient.inductionOn₃ f g h fun _ _ _ => rfl

/-- The morphism given by a relation. -/
def homOfRel {X Y : World T} (ρ : Relation X.app Y.app) : X ⟶ Y := ⟦ρ⟧

/-- **The repaired transcendental functor**: an object goes to its sheaf of
atoms, a relation to the induced morphism of sheaves. -/
noncomputable def toSheaf : World T ⥤ Sheaf (frameTopology T) (Type u) where
  obj X := X.app.atomSheaf
  map {X _} f := Quotient.liftOn f (fun ρ => ρ.sheafHom X.materialist)
    (fun _ _ h => Relation.sheafHom_eq_of_equiv X.materialist h)
  map_id X := Relation.sheafHom_idRel X.materialist
  map_comp {X Y _} f g := Quotient.inductionOn₂ f g fun ρ σ =>
    Relation.sheafHom_comp X.materialist Y.materialist ρ σ

theorem toSheaf_map_homOfRel {X Y : World T} (ρ : Relation X.app Y.app) :
    toSheaf.map (homOfRel ρ) = ρ.sheafHom X.materialist := rfl

instance : (toSheaf (T := T)).Faithful where
  map_injective {X _} f g h := by
    induction f using Quotient.inductionOn
    induction g using Quotient.inductionOn
    exact Quotient.sound (Relation.equiv_of_sheafHom_eq X.materialist h)

instance : (toSheaf (T := T)).Full where
  map_surjective {X Y} η :=
    ⟨homOfRel ((AtomMap.ofSheafHom η).toRelation Y.materialist),
      Relation.exists_sheafHom_eq X.materialist Y.materialist η⟩

/-- The object of a world determined by a sheaf on `T` (`Completion.lean`):
its elements are all the sections, and the postulate of materialism holds. -/
def ofSheaf (G : Sheaf (frameTopology T) (Type u)) : World T :=
  ⟨(FrameSheaf.ofSheaf G).Elt, (FrameSheaf.ofSheaf G).toAppearing,
    (FrameSheaf.ofSheaf G).materialist⟩

/-- **Essential surjectivity**: every sheaf on `T` is, up to isomorphism, the
sheaf of atoms of an object of the world. -/
noncomputable def ofSheafIso (G : Sheaf (frameTopology T) (Type u)) :
    toSheaf.obj (ofSheaf G) ≅ G :=
  (FrameSheaf.sheafIso G).symm

instance : (toSheaf (T := T)).EssSurj where
  mem_essImage G := ⟨ofSheaf G, ⟨ofSheafIso G⟩⟩

instance : (toSheaf (T := T)).IsEquivalence where

/-- **The world, taken up to atoms, is equivalent to the category of sheaves
of sets on its transcendental.** -/
noncomputable def equivSheaf : World T ≌ Sheaf (frameTopology T) (Type u) :=
  toSheaf.asEquivalence

/-- The one-point object whose only element inexists. -/
def pt : World T := ⟨PUnit, point, point_strict.materialist⟩

/-- **The initial object is restored**: up to atoms, the one-point inexistent
object is initial (compare Finding 11, `no_initial_object`). -/
noncomputable def isInitialPt : IsInitial (pt (T := T)) :=
  have h : ∀ Y : World T, Nonempty (Relation (pt (T := T)).app Y.app) ∧
      ∀ ρ ρ' : Relation (pt (T := T)).app Y.app, ρ.Equiv ρ' :=
    fun Y => point_initial_up_to_atoms Y.app Y.materialist
  IsInitial.ofUniqueHom (fun Y => homOfRel (Classical.choice (h Y).1))
    (fun Y f => Quotient.inductionOn f fun _ => Quotient.sound ((h Y).2 _ _))

end World

/-! ## A Grothendieck topos -/

/-- A category is a **Grothendieck topos** when it is equivalent to the
category of sheaves of sets on a small site. This is the standard definition
(SGA 4, Exposé IV; Mac Lane–Moerdijk, *Sheaves in Geometry and Logic*,
ch. III). Mathlib has the notion of a site and of its sheaves but no name for
this predicate. -/
def IsGrothendieckTopos (E : Type (u + 1)) [Category.{u} E] : Prop :=
  ∃ (C : Type u) (_ : SmallCategory C) (J : GrothendieckTopology C),
    Nonempty (E ≌ Sheaf J (Type u))

/-- Sanity check on the definition: sheaves on the two-element frame `Prop`
(Badiou's classical world with degrees `µ` and `M`) form a Grothendieck
topos. -/
example : IsGrothendieckTopos.{0} (Sheaf (frameTopology Prop) (Type 0)) :=
  ⟨Prop, inferInstance, frameTopology Prop, ⟨CategoryTheory.Equivalence.refl⟩⟩

/-- **"A world, as a site of being-there, is a Grothendieck topos"** (p. 295),
for the world taken up to atoms. -/
theorem world_isGrothendieckTopos : IsGrothendieckTopos (World T) :=
  ⟨T, inferInstance, frameTopology T, ⟨World.equivSheaf⟩⟩

/-- The site is the transcendental with its **canonical** topology. -/
theorem world_equiv_canonical :
    Nonempty (World T ≌ Sheaf (Sheaf.canonicalTopology T) (Type u)) := by
  rw [← frameTopology_eq_canonical]
  exact ⟨World.equivSheaf⟩

/-- Like every Grothendieck topos, the world (up to atoms) is an elementary
topos; in particular it has a **subobject classifier**, an object of truth
values. -/
instance World.hasSubobjectClassifier : HasSubobjectClassifier (World T) :=
  ⟨⟨(Classical.choice (HasSubobjectClassifier.exists_classifier
    (C := Sheaf (frameTopology T) (Type u)))).ofEquivalence World.equivSheaf.symm⟩⟩

/-- **Badiou's own wording** (p. 295): "the category of all the sheaves that go
from the transcendental T towards all the objects of type (A, Id)". Since the
existential strata `F_A` are not presheaves (Finding 2), we take each object's
sheaf of atoms: the full subcategory of sheaves on `T` isomorphic to the sheaf
of atoms of some object. -/
abbrev AtomSheaves (T : Type u) [Order.Frame T] : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun F : Sheaf (frameTopology T) (Type u) =>
    ∃ X : World T, Nonempty (X.app.atomSheaf ≅ F))

instance : (ObjectProperty.ι (fun F : Sheaf (frameTopology T) (Type u) =>
    ∃ X : World T, Nonempty (X.app.atomSheaf ≅ F))).EssSurj where
  mem_essImage F := ⟨⟨F, World.ofSheaf F, ⟨World.ofSheafIso F⟩⟩, ⟨Iso.refl _⟩⟩

instance : (ObjectProperty.ι (fun F : Sheaf (frameTopology T) (Type u) =>
    ∃ X : World T, Nonempty (X.app.atomSheaf ≅ F))).IsEquivalence where

/-- The category of p. 295, read literally, is a Grothendieck topos: by
essential surjectivity it is all of `Sh(T)`. -/
theorem atomSheaves_isGrothendieckTopos : IsGrothendieckTopos (AtomSheaves T) :=
  ⟨T, inferInstance, frameTopology T, ⟨(ObjectProperty.ι _).asEquivalence⟩⟩

/-! ## The literal category, under each reading of the postulate -/

/-- Objects under the **strict** postulate (`Strict.lean`): every atom is
prescribed by exactly one element. -/
structure StrictWorld (T : Type u) [Order.Frame T] : Type (u + 1) where
  /-- The underlying multiple. -/
  carrier : Type u
  /-- The function of appearing. -/
  app : Appearing T carrier
  /-- Every atom has exactly one prescribing element. -/
  strict : app.StrictMaterialist

namespace StrictWorld

/-- Badiou's category exactly as he defines it, on strict objects: morphisms
are relations, with no identification. -/
instance category : Category (StrictWorld T) where
  Hom X Y := Relation X.app Y.app
  id X := Relation.idRel X.app
  comp f g := Relation.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The transcendental functor on strict objects. -/
noncomputable def toSheaf : StrictWorld T ⥤ Sheaf (frameTopology T) (Type u) where
  obj X := X.app.atomSheaf
  map {X _} ρ := Relation.sheafHom ρ X.strict.materialist
  map_id X := Relation.sheafHom_idRel X.strict.materialist
  map_comp {X Y _} ρ σ := Relation.sheafHom_comp X.strict.materialist Y.strict.materialist ρ σ

instance : (toSheaf (T := T)).Faithful where
  map_injective {X Y} _ _ h := Relation.ext' (funext fun a =>
    Y.app.strict_injective Y.strict
      (Relation.equiv_of_sheafHom_eq X.strict.materialist h a))

instance : (toSheaf (T := T)).Full where
  map_surjective {X Y} η :=
    ⟨(AtomMap.ofSheafHom η).toRelation Y.strict.materialist,
      Relation.exists_sheafHom_eq X.strict.materialist Y.strict.materialist η⟩

instance : (toSheaf (T := T)).EssSurj where
  mem_essImage G :=
    ⟨⟨(FrameSheaf.ofSheaf G).Elt, (FrameSheaf.ofSheaf G).toAppearing,
      (FrameSheaf.ofSheaf G).strict⟩, ⟨(FrameSheaf.sheafIso G).symm⟩⟩

instance : (toSheaf (T := T)).IsEquivalence where

/-- **Under the strict postulate, Badiou's category as he defines it is a
Grothendieck topos.** This is Fourman and Scott's theorem that complete
`Ω`-sets form the topos of sheaves on `Ω`. -/
theorem isGrothendieckTopos : IsGrothendieckTopos (StrictWorld T) :=
  ⟨T, inferInstance, frameTopology T, ⟨toSheaf.asEquivalence⟩⟩

end StrictWorld

/-- Objects under the **existence** reading of the postulate (the reading used
throughout, forced by p. 251), with Badiou's relations as morphisms and no
identification: the category exactly as he defines it. -/
structure LitWorld (T : Type u) [Order.Frame T] : Type (u + 1) where
  /-- The underlying multiple. -/
  carrier : Type u
  /-- The function of appearing. -/
  app : Appearing T carrier
  /-- Every atom is real. -/
  materialist : app.Materialist

namespace LitWorld

instance category : Category (LitWorld T) where
  Hom X Y := Relation X.app Y.app
  id X := Relation.idRel X.app
  comp f g := Relation.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- **Finding 11, in topos-theoretic form.** Badiou's category exactly as he
defines it is not a Grothendieck topos, whatever the transcendental: every
category of sheaves on a small site has an initial object, and this one has
none (`no_initial_object`). -/
theorem not_isGrothendieckTopos : ¬ IsGrothendieckTopos (LitWorld T) := by
  rintro ⟨C, _, J, ⟨e⟩⟩
  have : HasInitial (LitWorld T) := Adjunction.hasColimitsOfShape_of_equivalence e.functor
  let I : LitWorld T := ⊥_ (LitWorld T)
  obtain ⟨B, WB, hB, ρ₁, ρ₂, hne⟩ := no_initial_object I.app I.materialist
  let Y : LitWorld T := ⟨B, WB, hB⟩
  exact hne (congrArg Relation.toFun (initialIsInitial.hom_ext (show I ⟶ Y from ρ₁) ρ₂))

end LitWorld

end LogicsOfWorlds
