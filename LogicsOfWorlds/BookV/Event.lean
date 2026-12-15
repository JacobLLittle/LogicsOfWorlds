import LogicsOfWorlds.BookV.Change
import LogicsOfWorlds.Strict

/-!
# Book V: the event as a passage between two indexings (LoW pp. 376–396)

`BookV.Change` shows that inside one transcendental indexing a strong
singularity is impossible (`no_strong_singularity`). Badiou knows this:
"If `A` is a singularity … the equation is also formally impossible. But in
this case, it may be that the existential power of the singularity subverts
the regime of the possible" (p. 393). He then describes the outcome as a
*passage* between two states of the object: "The inexistent was
transcendentally evaluated by the minimum; it is now, in its post-evental
figure, evaluated by the maximum" (p. 394), and on the death of an element:
"the passage `(Eδ = p) → (Eδ = µ)`" (p. 395).

So we read the event as a pair of indexings of the same multiple `A` on the
same transcendental `T`: the object `before` (at the flash of the site) and
the object `after` (once "logic takes back its rights", p. 394). The
equation `(EA ⇒ EØA) = M` relates the site's existence at the flash to the
inexistent's existence afterwards. With this reading:

* the event is consistent (`swap_isEvent`);
* "the existential absolutization of the inexistent" is a theorem
  (`IsEvent.absolutizes`);
* destruction is forced (`IsEvent.destruction`): if the inexistent was
  unique before and the world after the event obeys the postulate of
  materialism, some element that existed must die;
* but two of Badiou's further claims fail. The element that dies can be the
  site itself, so nothing *else* need be destroyed (`Swap`); and if the
  inexistent was unique only transcendentally (which is all Book IV proves),
  no element need die at all (`NoDeath`).
-/

namespace LogicsOfWorlds

namespace BookV

/-- A **change** of the multiple `A` in a world with transcendental `T`: the
indexing of `A` at the flash of the site (`before`), the indexing once the
site has vanished (`after`), the site `s` (standing for `A ∈ A`) and the
proper inexistent `Ø` of the object before the change.

**NOTE.** Badiou does not say whether the transcendental itself changes. We
keep `T` fixed, as his formulas do (they compare `EØA = µ` and `EØA = M` in
one `T`). -/
structure Change (T : Type*) [Order.Frame T] (A : Type*) where
  before : Appearing T A
  after : Appearing T A
  site : A
  inex : A
  inex_before : IsInexistent before inex

namespace Change

variable {T : Type*} [Order.Frame T] {A : Type*} (C : Change T A)

/-- The value `EA ⇒ EØA`, with `EA` read at the flash and `EØA` read after
it. -/
def sublationValue : T := C.before.E C.site ⇨ C.after.E C.inex

/-- **Event, or strong singularity** (p. 394), in the two-indexing reading:
the site is a singularity, `EA = M`, and it really affects the proper
inexistent, `(EA ⇒ EØA) = M`. -/
def IsEvent : Prop := IsSingularity C.before C.site ∧ C.sublationValue = ⊤

/-- A **weak singularity**: a singularity that is not an event. -/
def IsWeakSingularity : Prop := IsSingularity C.before C.site ∧ ¬ C.IsEvent

theorem sublationValue_eq_top_iff :
    C.sublationValue = ⊤ ↔ C.before.E C.site ≤ C.after.E C.inex :=
  himp_eq_top_iff

/-- **The existential absolutization of the inexistent** (p. 394): "The
inexistent was transcendentally evaluated by the minimum; it is now, in its
post-evental figure, evaluated by the maximum." -/
theorem IsEvent.absolutizes {C : Change T A} (h : C.IsEvent) : C.after.E C.inex = ⊤ :=
  top_le_iff.mp ((show C.before.E C.site = ⊤ from h.1) ▸
    (C.sublationValue_eq_top_iff.mp h.2))

/-- An event is exactly a singularity whose inexistent comes to exist
absolutely ("We have been nought, we shall be all", p. 394). -/
theorem isEvent_iff :
    C.IsEvent ↔ IsSingularity C.before C.site ∧ C.after.E C.inex = ⊤ := by
  refine ⟨fun h => ⟨h.1, h.absolutizes⟩, fun ⟨hs, hi⟩ => ⟨hs, ?_⟩⟩
  rw [sublationValue_eq_top_iff, hi]
  exact le_top

/-- **NOTE (facts in the two-indexing reading).** A fact of degree `p` would
satisfy the sublation equation as soon as the inexistent rises to at least
`p`. Badiou rules this out by fiat: a fact "behaves like a modification"
(p. 393), i.e. it is evaluated inside one indexing, where
`fact_not_sublates` applies. The two-indexing reading suggests a graded
notion of partial sublation that his table does not contain. -/
theorem fact_partial_sublation {p : T} (hs : C.before.E C.site = p) :
    C.sublationValue = ⊤ ↔ p ≤ C.after.E C.inex := by
  rw [sublationValue_eq_top_iff, hs]

/-- After an event, `Ø` no longer inexists. -/
theorem IsEvent.not_inexistent_after [Nontrivial T] {C : Change T A} (h : C.IsEvent) :
    ¬ IsInexistent C.after C.inex := fun hi =>
  top_ne_bot (α := T) (h.absolutizes.symm.trans hi)

/-- "There where existence now stands, the inexistent must return. … Every
object has one proper inexistent" (p. 378–379): if the world after the event
obeys the postulate of materialism, a *new* element inexists, and it is
absolutely different from everything (p. 395–396: "once `Eδ = µ`, we must
have, for every `x ∈ A`, `Id(δ, x) = µ`"). -/
theorem IsEvent.exists_new_inexistent [Nontrivial T] {C : Change T A} (h : C.IsEvent)
    (hM : C.after.Materialist) :
    ∃ δ, δ ≠ C.inex ∧ IsInexistent C.after δ ∧ ∀ x, C.after.Id δ x = ⊥ := by
  obtain ⟨δ, hδ⟩ := exists_inexistent C.after hM
  refine ⟨δ, ?_, hδ, Id_inexistent C.after hδ⟩
  rintro rfl
  exact h.not_inexistent_after hδ

/-- The **death** of an element (III.5, recalled p. 395): "the passage from
`Ex = p` to `Ex = µ`", with `p ≠ µ`. -/
def Dies (δ : A) : Prop := C.before.E δ ≠ ⊥ ∧ C.after.E δ = ⊥

/-- **Creation requires destruction** (p. 395–396): "since `ØA` ceases to
inexist … it is necessary that another element of `A`, whose value of
existence was `p`, with `p ≠ µ`, comes to occupy the position of the
inexistent."

This holds provided the inexistent was *ontologically* unique before the
event (`huniq`): no other element of `A` had existence `µ`. Book IV only
proves uniqueness up to prescribing the same atom (`inexistent_unique`), and
`NoDeath` below shows that with that weaker hypothesis the conclusion fails. -/
theorem IsEvent.destruction [Nontrivial T] {C : Change T A} (h : C.IsEvent)
    (hM : C.after.Materialist) (huniq : ∀ x, IsInexistent C.before x → x = C.inex) :
    ∃ δ, C.Dies δ ∧ ∀ x, C.after.Id δ x = ⊥ := by
  obtain ⟨δ, hne, hδ, hId⟩ := h.exists_new_inexistent hM
  exact ⟨δ, ⟨fun h0 => hne (huniq δ h0), hδ⟩, hId⟩

/-- Under the **strict postulate** (`Strict.lean`: every atom is prescribed by
exactly one element) for the world before the event, the inexistent is
unique as an element, and destruction follows. So the destruction claim of
p. 395 holds on the strict reading of the postulate and fails on the
existence reading (`NoDeath`). -/
theorem IsEvent.destruction_of_strict [Nontrivial T] {C : Change T A} (h : C.IsEvent)
    (hS : C.before.StrictMaterialist) (hM : C.after.Materialist) :
    ∃ δ, C.Dies δ ∧ ∀ x, C.after.Id δ x = ⊥ := by
  obtain ⟨z, -, huniq⟩ := C.before.strict_inexistent_unique hS
  exact h.destruction hM fun x hx => (huniq x hx).trans (huniq C.inex C.inex_before).symm

/-- The same, phrased as Badiou's moral: an event is not a pure enrichment of
appearing. Some element loses existence. -/
theorem IsEvent.not_enrichment [Nontrivial T] {C : Change T A} (h : C.IsEvent)
    (hM : C.after.Materialist) (huniq : ∀ x, IsInexistent C.before x → x = C.inex) :
    ¬ ∀ x, C.before.E x ≤ C.after.E x := by
  intro hmono
  obtain ⟨δ, ⟨hb, ha⟩, -⟩ := h.destruction hM huniq
  exact hb (le_bot_iff.mp (ha ▸ hmono δ))

/-- If, in addition, the site does not itself vanish into inexistence, the
element that dies is neither the inexistent nor the site: destruction
strikes a third element, as in Badiou's examples (the "prejudice about the
natural character of classes", p. 379). -/
theorem IsEvent.destruction_beyond_site [Nontrivial T] {C : Change T A} (h : C.IsEvent)
    (hM : C.after.Materialist) (huniq : ∀ x, IsInexistent C.before x → x = C.inex)
    (hsite : C.after.E C.site ≠ ⊥) :
    ∃ δ, C.Dies δ ∧ δ ≠ C.site ∧ δ ≠ C.inex := by
  obtain ⟨δ, ⟨hb, ha⟩, -⟩ := h.destruction hM huniq
  refine ⟨δ, ⟨hb, ha⟩, ?_, ?_⟩
  · rintro rfl
    exact hsite ha
  · rintro rfl
    exact hb C.inex_before

end Change

/-! ## Discrete objects over `Prop`

To build examples we use the simplest objects: over the two-valued
transcendental `Prop`, the elements satisfying `P` exist maximally and are
pairwise absolutely different, and the others inexist. -/

namespace Discrete

variable {A : Type*}

/-- `Id(x, y)` is true iff `x = y` and `x` exists. -/
def obj (P : A → Prop) : Appearing Prop A where
  Id x y := x = y ∧ P x
  symm _ _ := propext ⟨fun ⟨h, hx⟩ => ⟨h.symm, h ▸ hx⟩, fun ⟨h, hy⟩ => ⟨h.symm, h ▸ hy⟩⟩
  trans _ _ _ := fun ⟨⟨hxy, hx⟩, ⟨hyz, _⟩⟩ => ⟨hxy.trans hyz, hx⟩

theorem E_obj (P : A → Prop) (x : A) : (obj P).E x = P x :=
  propext ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem isInexistent_iff (P : A → Prop) (x : A) : IsInexistent (obj P) x ↔ ¬ P x := by
  rw [IsInexistent, E_obj]
  exact ⟨fun h hx => by rw [h] at hx; exact hx, fun h => propext ⟨fun hx => h hx, False.elim⟩⟩

/-- A discrete object with at least one inexistent obeys the postulate of
materialism. -/
theorem materialist (P : A → Prop) (z : A) (hz : ¬ P z) : (obj P).Materialist := by
  intro α hα
  by_cases h : ∃ x, α x
  · obtain ⟨x, hx⟩ := h
    have hPx : P x := ((hα.ax2 x x) ⟨hx, hx⟩).2
    refine ⟨x, funext fun y => propext ⟨fun hy => ?_, fun ⟨hxy, _⟩ => hxy ▸ hx⟩⟩
    exact ⟨((hα.ax2 x y) ⟨hx, hy⟩).1, hPx⟩
  · simp only [not_exists] at h
    refine ⟨z, funext fun y => propext ⟨fun hy => absurd hy (h y), fun ⟨_, hPz⟩ => absurd hPz hz⟩⟩

/-- A discrete object with exactly one inexistent obeys the strict postulate. -/
theorem strict (P : A → Prop) (z : A) (hz : ¬ P z) (huniq : ∀ y, ¬ P y → y = z) :
    (obj P).StrictMaterialist := by
  intro α hα
  obtain ⟨a, ha⟩ := materialist P z hz α hα
  refine ⟨a, ha, fun b hb => ?_⟩
  have hab : (obj P).atomOf b = (obj P).atomOf a := hb.symm.trans ha
  by_cases hPa : P a
  · have h' : (obj P).atomOf b a := by rw [hab]; exact ⟨rfl, hPa⟩
    exact h'.1
  · have hPb : ¬ P b := fun hPb => by
      have h' : (obj P).atomOf a b := by rw [← hab]; exact ⟨rfl, hPb⟩
      exact hPa h'.2
    exact (huniq b hPb).trans (huniq a hPa).symm

end Discrete

/-! ## Example 1: the swap. The event is consistent, and the only death is
the site's own.

`A = {Ø, s}`. Before: `s` exists maximally (a singularity), `Ø` inexists,
and it is the only inexistent. After: `Ø` exists maximally and `s` inexists.
Both objects obey the postulate of materialism. This is an event, and the
destruction it forces is the vanishing of the site itself: "Of us, only our
love is left" (p. 378). Nothing else need be destroyed. -/

namespace Swap

/-- `0` is the inexistent `Ø`, `1` is the site. -/
def C : Change Prop (Fin 2) where
  before := Discrete.obj (· = 1)
  after := Discrete.obj (· = 0)
  site := 1
  inex := 0
  inex_before := (Discrete.isInexistent_iff _ _).mpr (by decide)

theorem before_materialist : C.before.Materialist :=
  Discrete.materialist _ 0 (by decide)

theorem after_materialist : C.after.Materialist :=
  Discrete.materialist _ 1 (by decide)

theorem inex_unique : ∀ x, IsInexistent C.before x → x = C.inex := by
  intro x hx
  rw [show C.before = Discrete.obj (· = 1) from rfl, Discrete.isInexistent_iff] at hx
  change x = 0
  omega

/-- The swap is an event. So the two-indexing reading of the strong
singularity is consistent, unlike the one-indexing reading
(`no_strong_singularity`). -/
theorem isEvent : C.IsEvent := by
  rw [Change.isEvent_iff]
  refine ⟨?_, ?_⟩
  · change (Discrete.obj (· = (1 : Fin 2))).E 1 = ⊤
    rw [Discrete.E_obj]
    exact eq_true rfl
  · change (Discrete.obj (· = (0 : Fin 2))).E 0 = ⊤
    rw [Discrete.E_obj]
    exact eq_true rfl

/-- The swap survives the strict reading of the postulate: both indexings
satisfy it. So Finding 16 (only the site need die) holds on either reading. -/
theorem before_strict : C.before.StrictMaterialist :=
  Discrete.strict _ 0 (by decide) (fun y hy => by
    change ¬ y = 1 at hy
    omega)

theorem after_strict : C.after.StrictMaterialist :=
  Discrete.strict _ 1 (by decide) (fun y hy => by
    change ¬ y = 0 at hy
    omega)

/-- The only element that dies is the site. -/
theorem only_site_dies : ∀ δ, C.Dies δ → δ = C.site := by
  rintro δ ⟨hb, -⟩
  change δ = 1
  by_contra hne
  apply hb
  change (Discrete.obj (· = (1 : Fin 2))).E δ = ⊥
  rw [Discrete.E_obj]
  exact eq_false hne

end Swap

/-! ## Example 2: an event with no death at all.

`A = {Ø, Ø', s}`. Before: only `s` exists, so `Ø` and `Ø'` both inexist.
They are transcendentally identical (they prescribe the same atom, as Book IV
proves, p. 342) but ontologically distinct. After: `Ø` and `s` exist
maximally and `Ø'` inexists. Both objects obey the postulate of materialism,
the change is an event, and *no element dies*: the element that occupies the
place of the inexistent after the event (`Ø'`) already inexisted before.

So the destruction claimed on p. 379 and p. 395 ("another element of the site
must cease to exist", "another element of `A`, whose value of existence was
`p`, with `p ≠ µ`, comes to occupy the position of the inexistent") needs the
proper inexistent to be unique *as an element*, which Book IV does not
establish and which is false in general. -/

namespace NoDeath

/-- `0 = Ø`, `1 = Ø'`, `2 = s`. -/
def C : Change Prop (Fin 3) where
  before := Discrete.obj (· = 2)
  after := Discrete.obj (· ≠ 1)
  site := 2
  inex := 0
  inex_before := (Discrete.isInexistent_iff _ _).mpr (by decide)

theorem before_materialist : C.before.Materialist :=
  Discrete.materialist _ 0 (by decide)

theorem after_materialist : C.after.Materialist :=
  Discrete.materialist _ 1 (by decide)

theorem isEvent : C.IsEvent := by
  rw [Change.isEvent_iff]
  refine ⟨?_, ?_⟩
  · change (Discrete.obj (· = (2 : Fin 3))).E 2 = ⊤
    rw [Discrete.E_obj]
    exact eq_true rfl
  · change (Discrete.obj (· ≠ (1 : Fin 3))).E 0 = ⊤
    rw [Discrete.E_obj]
    exact eq_true (by decide)

/-- Before the event, `Ø` and `Ø'` are distinct inexistents: the proper
inexistent is not unique as an element. -/
theorem two_inexistents :
    IsInexistent C.before 0 ∧ IsInexistent C.before 1 ∧ (0 : Fin 3) ≠ 1 :=
  ⟨(Discrete.isInexistent_iff _ _).mpr (by decide),
   (Discrete.isInexistent_iff _ _).mpr (by decide), by decide⟩

/-- No element dies. -/
theorem no_death : ∀ δ, ¬ C.Dies δ := by
  rintro δ ⟨hb, ha⟩
  change (Discrete.obj (· = (2 : Fin 3))).E δ ≠ ⊥ at hb
  change (Discrete.obj (· ≠ (1 : Fin 3))).E δ = ⊥ at ha
  rw [Discrete.E_obj] at hb ha
  have h2 : δ = 2 := by
    by_contra hne
    exact hb (eq_false hne)
  subst h2
  exact (ha ▸ (by decide : (2 : Fin 3) ≠ 1) : (⊥ : Prop))

end NoDeath

end BookV

end LogicsOfWorlds
