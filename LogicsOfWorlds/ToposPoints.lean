import LogicsOfWorlds.FrameSite
import LogicsOfWorlds.BookVI.Atonic
import Mathlib.CategoryTheory.Sites.Point.Category
import Mathlib.CategoryTheory.Sites.Point.Conservative
import LogicsOfWorlds.BookVI.Spatial

/-!
# Badiou's points are the points of the topos (Book III meets Book VI)

`WorldTopos.lean` shows that a world, taken up to atoms, is the topos of
sheaves on the site `(T, territories)`. Book VI defines the points of a world
directly on the transcendental:

> "We call 'point' of `T` a surjective homomorphism of `T` on `T0`." (p. 438)

that is, a frame homomorphism `T → {0, 1}` (`BookVI.Point`). Topos theory has
its own notion of a point. Mathlib's `GrothendieckTopology.Point` is the
*fiber functor* of SGA 4 (Exposé IV, 6.3): a functor `Φ` from the site to
sets whose category of elements is cofiltered, and which sends every covering
family to a jointly surjective one. Points of a topos given by a site are
fiber functors on the site (SGA 4 IV 6.3), so these are the points of the
topos that a world is.

This file proves that the two notions agree.

* `SitePoint.toPoint`: a point `Φ` of the site gives a Badiou point, which
  affirms `p` exactly when the fiber `Φ(p)` is inhabited.
* `SitePoint.ofPoint`: a Badiou point gives a point of the site, whose fiber
  over `p` is a singleton if the point affirms `p` and empty otherwise.
* `SitePoint.toPoint_ofPoint`: there and back is the identity, and
  `SitePoint.ofPointToPointIso`: every point of the site is isomorphic to the
  one its Badiou point gives back (the fibers of a point of the site have at
  most one element, `SitePoint.fiber_subsingleton`).
* `SitePoint.isEmpty_iff`: a world has no points in Badiou's sense exactly
  when its topos has none.
* `SitePoint.hasEnoughPoints_iff`: the topos has enough points (Mathlib's
  `HasEnoughPoints`: a small conservative family of points, SGA 4 IV 6.5)
  exactly when Badiou's points "summarize" the world (`BookVI.EnoughPoints`,
  `BookVI/Spatial.lean`).
* `Tree.site_isEmpty_point`: so Badiou's atonic worlds, such as the explicit
  one of `BookVI/Atonic.lean`, are Grothendieck toposes without points;
  `Tree.degrees_hasEnoughPoints`, `chain_hasEnoughPoints`,
  `classical_hasEnoughPoints_iff` transfer Book VI's other examples.
-/

universe w u

open CategoryTheory Opposite

namespace LogicsOfWorlds

variable {T : Type u} [Order.Frame T]

/-- The sieve on `ΣB` of the degrees below some member of `B`. -/
def belowSieve (B : Set T) : Sieve (sSup B) where
  arrows := fun ⦃q⦄ _ => ∃ s ∈ B, q ≤ s
  downward_closed := fun ⟨s, hs, hq⟩ g => ⟨s, hs, (leOfHom g).trans hq⟩

/-- `B` is a territory of `ΣB`, so this sieve covers. -/
theorem belowSieve_mem (B : Set T) : belowSieve B ∈ frameTopology T (sSup B) :=
  mem_frameTopology.mpr (sSup_le fun s hs => le_sSup ⟨homOfLE (le_sSup hs), s, hs, le_rfl⟩)

namespace SitePoint

section ToPoint

variable (Φ : (frameTopology T).Point.{w})

/-- Each fiber of a point of the site has at most one element: two elements
over the same degree have a common refinement, and `T` is thin. -/
theorem fiber_subsingleton (p : T) : Subsingleton (Φ.fiber.obj p) := by
  constructor
  intro a b
  obtain ⟨W, f, g, -⟩ :=
    IsCofilteredOrEmpty.cone_objs (Φ.fiber.elementsMk p a) (Φ.fiber.elementsMk p b)
  have hfg : f.hom = g.hom := Subsingleton.elim _ _
  calc a = Φ.fiber.map f.hom W.val := f.map_val.symm
    _ = Φ.fiber.map g.hom W.val := by rw [hfg]
    _ = b := g.map_val

/-- **From a point of the topos to a point of the world**: affirm `p` when
the fiber over `p` is inhabited. -/
def toPoint : BookVI.Point T where
  φ p := Nonempty (Φ.fiber.obj p)
  map_inf p q := by
    constructor
    · rintro ⟨x⟩
      exact ⟨⟨Φ.fiber.map (homOfLE inf_le_left) x⟩, ⟨Φ.fiber.map (homOfLE inf_le_right) x⟩⟩
    · rintro ⟨⟨x⟩, ⟨y⟩⟩
      obtain ⟨W, f, g, -⟩ :=
        IsCofilteredOrEmpty.cone_objs (Φ.fiber.elementsMk p x) (Φ.fiber.elementsMk q y)
      exact ⟨Φ.fiber.map (homOfLE (le_inf (leOfHom f.hom) (leOfHom g.hom))) W.val⟩
  map_sSup B := by
    constructor
    · rintro ⟨x⟩
      obtain ⟨Y, -, ⟨s, hs, hYs⟩, y, -⟩ :=
        Φ.jointly_surjective (belowSieve B) (belowSieve_mem B) x
      exact ⟨s, hs, ⟨Φ.fiber.map (homOfLE hYs) y⟩⟩
    · rintro ⟨s, hs, ⟨x⟩⟩
      exact ⟨Φ.fiber.map (homOfLE (le_sSup hs)) x⟩
  surj := by
    refine ⟨?_, sSup (∅ : Set T), ?_⟩
    · obtain ⟨e⟩ := IsCofiltered.nonempty (C := Φ.fiber.Elements)
      exact ⟨e.obj, ⟨e.val⟩⟩
    · rintro ⟨x⟩
      obtain ⟨Y, -, ⟨s, hs, -⟩, -⟩ :=
        Φ.jointly_surjective (belowSieve ∅) (belowSieve_mem ∅) x
      simp at hs

end ToPoint

section OfPoint

variable (x : BookVI.Point T)

/-- The fiber functor of a Badiou point: a singleton over the degrees it
affirms, empty elsewhere. -/
def fiberOf : T ⥤ Type u where
  obj p := ULift.{u} (PLift (x.φ p))
  map f := ↾(fun h => ⟨⟨x.mono (leOfHom f) h.down.down⟩⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : IsCofiltered (fiberOf x).Elements where
  cone_objs a b :=
    ⟨(fiberOf x).elementsMk (a.obj ⊓ b.obj)
        ⟨⟨(x.map_inf _ _).mpr ⟨a.val.down.down, b.val.down.down⟩⟩⟩,
      Functor.Elements.homMk (homOfLE inf_le_left) rfl,
      Functor.Elements.homMk (homOfLE inf_le_right) rfl, trivial⟩
  cone_maps a _ _ _ := ⟨a, 𝟙 a, Functor.Elements.hom_ext (Subsingleton.elim _ _)⟩
  nonempty := ⟨(fiberOf x).elementsMk ⊤ ⟨⟨x.top⟩⟩⟩

/-- **From a point of the world to a point of the topos.** -/
def ofPoint : (frameTopology T).Point.{u} where
  fiber := fiberOf x
  initiallySmall := by
    have : EssentiallySmall.{u} (fiberOf x).Elements := essentiallySmallSelf _
    exact initiallySmall_of_essentiallySmall _
  jointly_surjective {p} R hR h := by
    have hφ : x.φ (sSup {q | ∃ f : q ⟶ p, R.arrows f}) :=
      x.mono (mem_frameTopology.mp hR) h.down.down
    obtain ⟨q, ⟨f, hf⟩, hq⟩ := (x.map_sSup _).mp hφ
    exact ⟨q, f, hf, ⟨⟨hq⟩⟩, rfl⟩

/-- There and back: the Badiou point of `ofPoint x` is `x`. -/
theorem toPoint_ofPoint : toPoint (ofPoint x) = x :=
  BookVI.Point.ext (funext fun _ => propext ⟨fun ⟨h⟩ => h.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩)

end OfPoint

/-- Back and there: every point of the site is isomorphic to the point given
by its Badiou point. -/
noncomputable def ofPointToPointIso (Φ : (frameTopology T).Point.{u}) :
    ofPoint (toPoint Φ) ≅ Φ where
  hom := ⟨{ app := fun _ => ↾(fun a => ⟨⟨⟨a⟩⟩⟩)
            naturality := fun _ _ _ => rfl }⟩
  inv := ⟨{ app := fun _ => ↾(fun h => Classical.choice h.down.down)
            naturality := fun _ q _ => ConcreteCategory.hom_ext _ _ fun _ =>
              @Subsingleton.elim _ (fiber_subsingleton Φ q) _ _ }⟩
  hom_inv_id := GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl))
  inv_hom_id := GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun p =>
    ConcreteCategory.hom_ext _ _ fun _ => @Subsingleton.elim _ (fiber_subsingleton Φ p) _ _))

/-- Points of the site with the same Badiou point are isomorphic. -/
noncomputable def isoOfToPointEq {Φ Ψ : (frameTopology T).Point.{u}}
    (h : toPoint Φ = toPoint Ψ) : Φ ≅ Ψ :=
  (ofPointToPointIso Φ).symm ≪≫ eqToIso (congrArg ofPoint h) ≪≫ ofPointToPointIso Ψ

/-- **A world has points (Book VI) exactly when its topos has points.** -/
theorem isEmpty_iff : IsEmpty (frameTopology T).Point.{u} ↔ IsEmpty (BookVI.Point T) :=
  ⟨fun h => ⟨fun x => h.false (ofPoint x)⟩, fun h => ⟨fun Φ => h.false (toPoint Φ)⟩⟩

/-! ### Enough points -/

/-- The points of the site that come from Badiou points. -/
def badiouPoints : ObjectProperty (frameTopology T).Point.{u} := fun Φ => ∃ x, ofPoint x = Φ

instance : ObjectProperty.Small.{u} (badiouPoints (T := T)) :=
  small_range (ofPoint (T := T))

/-- If Badiou's points summarize the world (`BookVI.EnoughPoints`), they form
a conservative family of points of the topos. -/
theorem isConservative_of_enoughPoints (h : BookVI.EnoughPoints T) :
    (badiouPoints (T := T)).IsConservativeFamilyOfPoints :=
  ObjectProperty.IsConservativeFamilyOfPoints.mk' fun p S hS => by
    rw [mem_frameTopology]
    by_contra hp
    obtain ⟨x, hxp, hxs⟩ := BookVI.enoughPoints_iff.mp h _ _ hp
    obtain ⟨Y, g, hg, y, -⟩ := hS ⟨ofPoint x, x, rfl⟩ ⟨⟨hxp⟩⟩
    exact hxs (x.mono (le_sSup ⟨g, hg⟩) y.down.down)

/-- **A world's topos has enough points exactly when Badiou's points
summarize the world** (Book VI, `BookVI.EnoughPoints`). -/
theorem hasEnoughPoints_iff :
    GrothendieckTopology.HasEnoughPoints.{u, u, u} (frameTopology T) ↔ BookVI.EnoughPoints T := by
  constructor
  · rintro ⟨P, hsmall, hP⟩
    refine BookVI.enoughPoints_iff.mpr fun p q hpq => ?_
    by_contra hno
    push Not at hno
    apply hpq
    have hmem : Sieve.ofArrows (fun _ : Unit => p ⊓ q) (fun _ => homOfLE inf_le_left) ∈
        frameTopology T p := by
      rw [hP.jointly_reflect_ofArrows_mem_of_small]
      intro Φ x
      obtain ⟨y⟩ := ((toPoint Φ.obj).map_inf p q).mpr ⟨⟨x⟩, hno (toPoint Φ.obj) ⟨x⟩⟩
      exact ⟨(), y, @Subsingleton.elim _ (fiber_subsingleton Φ.obj p) _ _⟩
    refine (mem_frameTopology.mp hmem).trans ((sSup_le ?_).trans (inf_le_right (a := p)))
    rintro r ⟨f, hf⟩
    obtain ⟨_, a, -⟩ := (Sieve.mem_ofArrows_iff _ _ f).mp hf
    exact leOfHom a
  · intro h
    exact ⟨⟨badiouPoints, inferInstance, isConservative_of_enoughPoints h⟩⟩

end SitePoint

/-- **Atonic worlds are toposes with no points at all**, and so certainly
not with enough. -/
theorem not_hasEnoughPoints_of_atonic [IsEmpty (BookVI.Point T)] (h : (⊤ : T) ≠ ⊥) :
    ¬ GrothendieckTopology.HasEnoughPoints.{u, u, u} (frameTopology T) := fun he =>
  BookVI.not_enoughPoints_of_atonic h (SitePoint.hasEnoughPoints_iff.mp he)

/-- **Atonic worlds are toposes without points.** The explicit atonic world of
`BookVI/Atonic.lean` (regular degrees of the binary tree, a nontrivial
classical world) has a topos of sheaves with no point at all, in any
universe. -/
theorem Tree.site_isEmpty_point : IsEmpty (frameTopology BookVI.Tree.World).Point.{w} :=
  ⟨fun Φ => BookVI.Tree.atonic.false (SitePoint.toPoint Φ)⟩

/-! ### Book VI's examples, as toposes -/

/-- The explicit atonic world's topos does not have enough points. -/
theorem Tree.world_not_hasEnoughPoints :
    ¬ GrothendieckTopology.HasEnoughPoints.{0, 0, 0} (frameTopology BookVI.Tree.World) :=
  have : IsEmpty (BookVI.Point BookVI.Tree.World) := BookVI.Tree.atonic
  not_hasEnoughPoints_of_atonic BookVI.Tree.nontrivial

/-- The intuitionistic tree world, whose classical shadow is the atonic world,
has a topos with enough points (its histories). -/
theorem Tree.degrees_hasEnoughPoints :
    GrothendieckTopology.HasEnoughPoints.{0, 0, 0} (frameTopology BookVI.Tree.Degrees) :=
  SitePoint.hasEnoughPoints_iff.mpr BookVI.Tree.degrees_enoughPoints

/-- Every complete chain of degrees (such as `[0, 1]`) gives a topos with
enough points. -/
theorem chain_hasEnoughPoints {L : Type u} [CompleteLinearOrder L] :
    GrothendieckTopology.HasEnoughPoints.{u, u, u} (frameTopology L) :=
  SitePoint.hasEnoughPoints_iff.mpr BookVI.chain_enoughPoints

/-- A classical world gives a topos with enough points exactly when it is
atomic. -/
theorem classical_hasEnoughPoints_iff {B : Type u} [CompleteBooleanAlgebra B] :
    GrothendieckTopology.HasEnoughPoints.{u, u, u} (frameTopology B) ↔ IsAtomic B :=
  SitePoint.hasEnoughPoints_iff.trans BookVI.enoughPoints_iff_atomic

end LogicsOfWorlds
