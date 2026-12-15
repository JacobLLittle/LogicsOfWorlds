import LogicsOfWorlds.BookV.Event
import LogicsOfWorlds.BookVI.Points

/-!
# Book V follow-up: events that change the transcendental

`BookV/Event.lean` reads an event as a passage between two indexings of the
same multiple on the *same* transcendental. Section 5 of Book V's formal
exposition is titled "Destruction and recasting of the transcendental"
(p. 394), and the conceptual exposition ends: "if transcendental indexing is
indeed the (logical) base of the world, it is with good reason that we can
say, along with the Internationale: 'The earth shall rise on new
foundations'" (p. 380). So we allow the transcendental itself to change.

A **recasting** is a frame homomorphism `f : T → T'`, a map between
transcendentals that conserves conjunction and envelope: exactly the kind of
map Badiou uses for points in Book VI (p. 438). A change with recasting
consists of `f`, the indexing of `A` on `T` at the flash, and an indexing of
`A` on `T'` afterwards.

Results:

* Everything in `BookV/Event.lean` goes through: the inexistent is
  absolutized, the inexistent returns elsewhere, and destruction follows from
  a unique inexistent (`IsEvent.absolutizes`, `IsEvent.destruction`). The
  fixed-transcendental case is the identity recasting (`ofChange`).
* **A pure recasting is never an event** (`pure_not_event`): transporting
  the old indexing along `f`, without re-indexing, leaves the inexistent at
  `µ`. Changing the "base" of the world is not enough; the event needs a
  re-indexing of the object.
* **A point can turn a fact into a singularity** (`point_singularity`):
  recasting along a point `T → {0, 1}` (Book VI) that gives the fact's degree
  the value `1` makes the site exist maximally. So "deciding" (p. 437)
  promotes facts to singularities, but by the previous item never to events.
-/

namespace LogicsOfWorlds

namespace BookV

variable {T T' : Type*} [Order.Frame T] [Order.Frame T'] {A : Type*}

/-- Transport an object along a homomorphism of transcendentals. -/
def recastObj (f : FrameHom T T') (W : Appearing T A) : Appearing T' A where
  Id x y := f (W.Id x y)
  symm x y := by rw [W.symm]
  trans x y z := by
    rw [← InfHomClass.map_inf]
    exact OrderHomClass.mono f (W.trans x y z)

theorem recastObj_E (f : FrameHom T T') (W : Appearing T A) (x : A) :
    (recastObj f W).E x = f (W.E x) := rfl

/-- A **change with recasting of the transcendental**. -/
structure Recast (T T' : Type*) [Order.Frame T] [Order.Frame T'] (A : Type*) where
  f : FrameHom T T'
  before : Appearing T A
  after : Appearing T' A
  site : A
  inex : A
  inex_before : IsInexistent before inex

namespace Recast

variable (R : Recast T T' A)

/-- `EA ⇒ EØA`, with `EA` read at the flash and carried into the new
transcendental by `f`. -/
def sublationValue : T' := R.f (R.before.E R.site) ⇨ R.after.E R.inex

/-- An **event** with recasting: a singularity that really affects the
inexistent. -/
def IsEvent : Prop := IsSingularity R.before R.site ∧ R.sublationValue = ⊤

theorem IsEvent.absolutizes {R : Recast T T' A} (h : R.IsEvent) : R.after.E R.inex = ⊤ := by
  have h2 := himp_eq_top_iff.mp h.2
  rw [show R.before.E R.site = ⊤ from h.1, map_top] at h2
  exact top_le_iff.mp h2

/-- Destruction (p. 395) with recasting: if the inexistent was unique and the
new indexing obeys the postulate, an element that existed before inexists
after. -/
theorem IsEvent.destruction [Nontrivial T'] {R : Recast T T' A} (h : R.IsEvent)
    (hM : R.after.Materialist) (huniq : ∀ x, IsInexistent R.before x → x = R.inex) :
    ∃ δ, R.before.E δ ≠ ⊥ ∧ R.after.E δ = ⊥ ∧ ∀ x, R.after.Id δ x = ⊥ := by
  obtain ⟨δ, hδ⟩ := exists_inexistent R.after hM
  refine ⟨δ, fun h0 => ?_, hδ, Id_inexistent R.after hδ⟩
  have := huniq δ h0
  subst this
  exact top_ne_bot (α := T') (h.absolutizes.symm.trans hδ)

/-- The fixed-transcendental changes of `BookV/Event.lean` are the recastings
along the identity. -/
def ofChange (C : Change T A) : Recast T T A where
  f := FrameHom.id T
  before := C.before
  after := C.after
  site := C.site
  inex := C.inex
  inex_before := C.inex_before

theorem ofChange_isEvent_iff (C : Change T A) : (ofChange C).IsEvent ↔ C.IsEvent := Iff.rfl

/-- **A pure recasting leaves the inexistent inexistent**: if the new indexing
is just the old one carried along `f`, then `E'Ø = f(µ) = µ`. -/
theorem pure_inexistent (hR : R.after = recastObj R.f R.before) :
    R.after.E R.inex = ⊥ := by
  rw [hR, recastObj_E, show R.before.E R.inex = ⊥ from R.inex_before, map_bot]

/-- **A pure recasting is never an event** (in a nontrivial transcendental). -/
theorem pure_not_event [Nontrivial T'] (hR : R.after = recastObj R.f R.before) :
    ¬ R.IsEvent := fun h =>
  top_ne_bot (α := T') (h.absolutizes.symm.trans (R.pure_inexistent hR))

end Recast

/-- **A point turns a fact into a singularity.** Recast an object along a
point `x : T → {0, 1}` of its transcendental (Book VI). If the point gives
the degree of existence of the site the value `1`, the site exists maximally
in the recast object. -/
theorem point_singularity (W : Appearing T A) (x : BookVI.Point T) {s : A}
    (hx : x.φ (W.E s)) :
    IsSingularity (recastObj (BookVI.Point.toFrameHom x) W) s := by
  change x.φ (W.E s) = True
  exact eq_true hx

/-- …but the inexistent stays inexistent: the point does not make the
recast change an event. -/
theorem point_not_event (W : Appearing T A) (x : BookVI.Point T) {s o : A}
    (ho : IsInexistent W o) :
    ¬ (Recast.IsEvent
      { f := BookVI.Point.toFrameHom x, before := W, after := recastObj (BookVI.Point.toFrameHom x) W,
        site := s, inex := o, inex_before := ho } : Prop) :=
  Recast.pure_not_event _ rfl

end BookV

end LogicsOfWorlds
