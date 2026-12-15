import LogicsOfWorlds.BookI.TruthWorlds
import BeingAndEvent.Subject

/-!
# Resurrection: a truth that travels from world to world (LoW pp. 62–67, 70, 76)

Book I adds a fourth destination to the three figures of the subject:

> "a resurrection presupposes a new world, which generates the context for a new
> event, a new trace, a new body—in short, a truth-procedure under whose rule the
> occulted fragment places itself after having been extracted from its occultation"
> (p. 65);
>
> "every truth is eternal; of no truth can it be said, under the pretext that its
> historical world has disintegrated, that it is lost forever. That which suspends
> the consequences of a truth cannot simply amount to a change in the rules of
> appearing. An act is needed, of denial or occultation" (p. 66);
>
> "every faithful subject can also reincorporate into the evental present the
> fragment of truth whose bygone present had sunk under the bar of occultation. It
> is this reincorporation that we call resurrection" (p. 66);
>
> "a circulation of the present, which is to say an empirical historicization of the
> eternity of truths" (p. 67).

The text has no formal definition: Book I gives no map between worlds, and Books II–VII
treat one world at a time. To say anything we must supply the weakest possible
notion of "the same truth in another world", and then see which of Badiou's claims
survive.

## The model

A world's logic is its transcendental `T`, a frame. A truth shows itself there through
the *points* it decides (Book VI) and the *present* is the set of points the body can
treat (`Present.lean`). Two worlds are related by a **translation** of the rules of
appearing: a frame homomorphism `g : T₂ → T₁` from the new transcendental to the old
one, which reads each new degree as an old degree. It carries every old point to a new
point, `x ↦ x ∘ g` (`carry`). Carrying is functorial (`carry_comp`): this is the
"circulation of the present".

## Results

1. **Eternity, in one sense** (`carry`, `carry_comp`): *every* point can be carried
   along *every* translation, and carrying composes. No change of world loses a point.
2. **Resurrection, in another, depends on the new logic alone.** The old point is
   *resurrected* when its image is treatable in the new world (`Resurrects`). By
   `treatable_iff_coatom` this is the explicit condition `resurrects_iff_coatom` on
   `T₂` and `g`. The new *event, trace, body and site make no difference*
   (`reincorporates_indep`): two new events over one transcendental reincorporate exactly
   the same old fragments. They are needed for there to be a present at all, but what
   they bring in is decided by the logic.
3. **The claim of p. 66 is false in this model.** Badiou: a change in the rules of
   appearing cannot suspend the consequences of a truth; an act is needed. But
   `no_resurrection_into_three_places`: the old two-place world has a truth, the place
   `true`. Read through a translation into a three-place world it is still a point, but no
   body there can treat it, since that world has three coatoms (and the same holds in any
   `T₁` space with three places or more, the real line included, by `t1_no_truth`). The
   consequences are suspended by the change of logic alone. And
   `no_resurrection_of_truthless` says this is the rule: a world that admits no truth
   resurrects nothing.
4. **The cycle** (`occultation_and_return`, `occultation_and_return_treats`): the same point
   is treatable in the old world, untreatable in an intermediate world (occultation), and
   treatable again in a later one (resurrection); as bodies, it belongs to the first
   present, not to the second, and to the third. So resurrection is possible, but only into
   a world whose transcendental allows it, and the intermediate world need not be hostile
   by an *act*: its logic is enough.
5. **Naming** (`generic_not_named`): a generic part is never an element of the situation
   it is generic for, so a truth is generic only for a world that does not name it. In the
   extension it is named (`Subject.embedG_mem_Gdot_iff`). Occultation by "a full and pure
   transcendent Body ... (City, God, Race...)" (pp. 59–60) and genericity pull in opposite
   directions.
-/

open FirstOrder FirstOrder.Language
open ZFCForcing ZFCForcing.L_ZFC ZFCForcing.Model ZFCForcing.Forcing
open BeingAndEvent.Subject

namespace LogicsOfWorlds

namespace BookI

namespace Resurrection

variable {T₁ T₂ T₃ : Type*} [Order.Frame T₁] [Order.Frame T₂] [Order.Frame T₃]

/-! ## Translations and the circulation of points -/

/-- **Carrying a point along a translation.** `g : T₂ → T₁` reads each degree of the new
world as a degree of the old; the old point `x` then affirms the new degree `q` when it
affirms `g q`. -/
def carry (g : FrameHom T₂ T₁) (x : BookVI.Point T₁) : BookVI.Point T₂ :=
  BookVI.Point.ofFrameHom (x.toFrameHom.comp g)

@[simp] theorem carry_φ (g : FrameHom T₂ T₁) (x : BookVI.Point T₁) (q : T₂) :
    (carry g x).φ q ↔ x.φ (g q) := Iff.rfl

theorem carry_id (x : BookVI.Point T₁) : carry (FrameHom.id T₁) x = x :=
  BookVI.Point.ext (funext fun _ => rfl)

/-- **The circulation of the present** (p. 67): carrying along two translations in turn is
carrying along their composite. -/
theorem carry_comp (g₁ : FrameHom T₂ T₁) (g₂ : FrameHom T₃ T₂) (x : BookVI.Point T₁) :
    carry g₂ (carry g₁ x) = carry (g₁.comp g₂) x :=
  BookVI.Point.ext (funext fun _ => rfl)

/-! ## Resurrection -/

/-- **The old point is resurrected in the new world** when, carried there, it is treatable:
some body of some post-evental world over `T₂` can hold it. -/
def Resurrects (g : FrameHom T₂ T₁) (x : BookVI.Point T₁) : Prop :=
  Treatable (carry g x).toPointLike

/-- **The criterion.** The old point is resurrected iff the non-maximal new degrees that
it affirms through `g` have a largest element, which is then a coatom of `T₂`. -/
theorem resurrects_iff_coatom (g : FrameHom T₂ T₁) (x : BookVI.Point T₁) :
    Resurrects g x ↔
      ∃ s : T₂, IsCoatom s ∧ x.φ (g s) ∧ ∀ q : T₂, x.φ (g q) → q ≠ ⊤ → q ≤ s :=
  treatable_iff_coatom (carry g x)

/-- **No resurrection into a world without truths.** If no point of `T₂` is treatable
(no coatom, or three of them), then nothing is resurrected there. -/
theorem no_resurrection_of_truthless (h : ∀ y : BookVI.Point T₂, ¬ Treatable y.toPointLike)
    (g : FrameHom T₂ T₁) (x : BookVI.Point T₁) : ¬ Resurrects g x :=
  h (carry g x)

/-- A world with three coatoms resurrects nothing. -/
theorem no_resurrection_of_three_coatoms {a b c : T₂} (ha : IsCoatom a) (hb : IsCoatom b)
    (hc : IsCoatom c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : FrameHom T₂ T₁)
    (x : BookVI.Point T₁) : ¬ Resurrects g x :=
  no_resurrection_of_truthless (fun y => not_treatable_of_three_coatoms ha hb hc hab hac hbc y)
    g x

/-- A world without coatoms resurrects nothing. -/
theorem no_resurrection_of_no_coatom (h : ∀ s : T₂, ¬ IsCoatom s) (g : FrameHom T₂ T₁)
    (x : BookVI.Point T₁) : ¬ Resurrects g x :=
  no_resurrection_of_truthless (fun y => not_treatable_of_no_coatom h y) g x

/-! ## The new event, trace and body make no difference -/

/-- **The new present reincorporates the old fragment `F`** when every point of `F`, carried
into the new world, belongs to the present of the new event `C₂`. -/
def Reincorporates {A₂ : Type*} (g : FrameHom T₂ T₁) (F : Set (BookVI.Point T₁))
    (C₂ : BookV.Change T₂ A₂) : Prop :=
  ∀ x ∈ F, (carry g x).toPointLike ∈ present C₂

/-- Reincorporation is resurrection of every point of the fragment: it depends on the
transcendental and the translation alone. -/
theorem reincorporates_iff {A₂ : Type*} {g : FrameHom T₂ T₁} {F : Set (BookVI.Point T₁)}
    {C₂ : BookV.Change T₂ A₂} (h : C₂.IsEvent) (hS : C₂.after.StrictMaterialist) :
    Reincorporates g F C₂ ↔ ∀ x ∈ F, Resurrects g x := by
  unfold Reincorporates Resurrects
  rw [present_eq h hS]
  rfl

/-- **Two new events over one transcendental reincorporate the same fragments**, whatever
their sites, traces and bodies: "a new event, a new trace, a new body" (p. 65) are
required, but they do not decide what comes back. -/
theorem reincorporates_indep {A₂ A₂' : Type*} {g : FrameHom T₂ T₁} {F : Set (BookVI.Point T₁)}
    {C₂ : BookV.Change T₂ A₂} {C₂' : BookV.Change T₂ A₂'} (h : C₂.IsEvent)
    (hS : C₂.after.StrictMaterialist) (h' : C₂'.IsEvent) (hS' : C₂'.after.StrictMaterialist) :
    Reincorporates g F C₂ ↔ Reincorporates g F C₂' := by
  rw [reincorporates_iff h hS, reincorporates_iff h' hS']

/-! ## A two-place world and a three-place world -/

section Spaces

open TopologicalSpace

/-- In a `T₁` space with exactly two places, the point at one of them is treatable (the
construction of `t1_truth_iff`). -/
theorem treatable_placePoint_of_two {X : Type*} [TopologicalSpace X] [T1Space X] {y₁ y₂ : X}
    (h12 : y₁ ≠ y₂) (hall : ∀ z, z = y₁ ∨ z = y₂) :
    Treatable (placePoint y₂).toPointLike := by
  refine treatable_of_two_coatoms (isCoatom_coPlace y₁) (t := coPlace y₂) (fun U hU => ?_)
    (placePoint y₂) (Ne.symm h12) (fun h => h rfl)
  have hmiss : ∃ z, z ∉ U := by
    by_contra hno
    exact hU (eq_top_iff.2 fun z _ => by
      by_contra hz
      exact hno ⟨z, hz⟩)
  obtain ⟨z, hz⟩ := hmiss
  rcases hall z with rfl | rfl
  · exact Or.inl (le_coPlace_iff.2 hz)
  · exact Or.inr (le_coPlace_iff.2 hz)

/-- **The old truth.** The world `Opens Bool` has two places, `false` and `true`, and the
place `true` is a treatable point: it admits a truth. -/
theorem twoPlace_treatable : Treatable (placePoint (true : Bool)).toPointLike :=
  treatable_placePoint_of_two (y₁ := false) (by decide) (fun z => by cases z <;> simp)

/-- Carrying a place along the translation induced by a continuous map is applying the map. -/
theorem carry_comap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (y : X) : carry (Opens.comap f) (placePoint y) = placePoint (f y) :=
  BookVI.Point.ext (funext fun _ => rfl)

/-- The two places of `Bool` sit in a three-place world at `0` and `1`. -/
def inclusion : C(Bool, Fin 3) :=
  ⟨fun b => cond b 0 1, continuous_of_discreteTopology⟩

/-- Everything of the three-place world is gathered at the place `true`. -/
def collapse : C(Fin 3, Bool) := ContinuousMap.const (Fin 3) true

/-- **The claim of p. 66 fails.** The old world, two places, has a truth. The translation
into a three-place world (the two places sit inside it) carries the truth to a point there,
the place `0`, but no body of the three-place world can treat it: that world has three
coatoms. The consequences of the truth are suspended by the change of the rules of
appearing alone, with no act of denial or occultation. Any `T₁` space with three places or
more, the real line included, would serve as well (`t1_no_truth`). -/
theorem no_resurrection_into_three_places :
    Treatable (placePoint (true : Bool)).toPointLike ∧
      ¬ Resurrects (Opens.comap inclusion) (placePoint (true : Bool)) := by
  refine ⟨twoPlace_treatable, fun h => ?_⟩
  rw [Resurrects, carry_comap] at h
  exact t1_no_truth (y₁ := (0 : Fin 3)) (y₂ := 1) (y₃ := 2) (by decide) (by decide)
    (by decide) _ h

/-- **Occultation and return.** The same point is treatable in the old world, untreatable in
an intermediate world (the three-place world), and treatable again in the last world (the
three-place world gathered at one place, which is a two-place world again, with the
translation `collapse`). It is carried along two translations (`carry_comp`: their
composite carries it directly). -/
theorem occultation_and_return :
    Treatable (placePoint (true : Bool)).toPointLike ∧
      ¬ Treatable (carry (Opens.comap inclusion) (placePoint (true : Bool))).toPointLike ∧
      Treatable (carry (Opens.comap collapse)
        (carry (Opens.comap inclusion) (placePoint (true : Bool)))).toPointLike := by
  refine ⟨twoPlace_treatable, fun h => (no_resurrection_into_three_places).2 h, ?_⟩
  rw [carry_comap, carry_comap]
  exact twoPlace_treatable

/-- **The same cycle, as bodies.** In the canonical post-evental world over each
transcendental (the transcendental itself, trace `M`), a body treats the point exactly when
it is treatable (`canonical_treats_iff`). So the old present contains the point, the
intermediate present does not, and the new present contains it again. -/
theorem occultation_and_return_treats :
    Treats (canonical (Opens Bool)) ⊤ (placePoint (true : Bool)).toPointLike ∧
      ¬ Treats (canonical (Opens (Fin 3))) ⊤
        (carry (Opens.comap inclusion) (placePoint (true : Bool))).toPointLike ∧
      Treats (canonical (Opens Bool)) ⊤
        (carry (Opens.comap collapse)
          (carry (Opens.comap inclusion) (placePoint (true : Bool)))).toPointLike := by
  rw [canonical_treats_iff, canonical_treats_iff, canonical_treats_iff]
  exact occultation_and_return

end Spaces

/-! ## Naming and genericity -/

section Naming

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ℙ : ForcingPoset M}

/-- **A generic part is never named by the situation.** Under Badiou's principle of choice
(p. 365: every condition is dominated by two incompatible ones), no generic part is an
element of the situation `M`: its complement among the conditions would be a dense set of
`M` that it fails to meet. A truth is generic only for a world that does not name it. In the
extension it is named, by the canonical name of the generic part
(`Subject.embedG_mem_Gdot_iff`). -/
theorem generic_not_named (hP : ChoicePrincipleM ℙ) {G : Set M} (hG : IsGenericFilter ℙ G) :
    ¬ ∃ g : M, ∀ p : M, p ∈ G ↔ p ∈ₘ g := by
  rintro ⟨g, hg⟩
  have hD : Def1 M (fun p => ¬ p ∈ₘ g) := (Def1.mem_const g).not
  have hdense : IsDenseM ℙ (sepM ℙ.P hD) := by
    refine ⟨sepM_sub hD, fun p hp => ?_⟩
    obtain ⟨q, r, hq, hr, hqr⟩ := hP p hp
    by_cases hqG : q ∈ G
    · have hrG : r ∉ G := fun hrG => by
        obtain ⟨s, -, hsq, hsr⟩ := hG.compat hqG hrG
        exact hqr ⟨s, ple_mem_left ℙ hsq, hsq, hsr⟩
      exact ⟨r, (mem_sepM hD).2 ⟨ple_mem_left ℙ hr, fun h => hrG ((hg r).2 h)⟩, hr⟩
    · exact ⟨q, (mem_sepM hD).2 ⟨ple_mem_left ℙ hq, fun h => hqG ((hg q).2 h)⟩, hq⟩
  obtain ⟨p, hpG, hpD⟩ := hG.generic _ hdense
  exact ((mem_sepM hD).1 hpD).2 ((hg p).1 hpG)

end Naming

end Resurrection

end BookI

end LogicsOfWorlds
