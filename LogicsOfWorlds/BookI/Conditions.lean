import LogicsOfWorlds.BookI.Present
import LogicsOfWorlds.BookVI.Atonic
import Mathlib.Data.ENat.Lattice

/-!
# The five conditions for a truth (Book VII p. 490–491) and "What is it to
# live?" (Conclusion, pp. 507–514)

Book VII ends its formal theory of the body with five conditions for a body to
treat a point, "in an order of decreasing generality" (p. 490):

1. the transcendental has points (the world is not **atonic**);
2. there is an event (the world is not **stable**);
3. "there must exist enough elements of the site which are incorporated into
   the evental present … in order for there to constitute itself—over and
   above `ε` itself—a coherent body" (not **inconsequential**);
4. "there must exist elements `x` other than `ε` that decide `φ`" (not
   **inactive**);
5. "the envelope of the efficacious part `C_φ` must differ from `ε`" (not
   **inorganic**).

"This system of five conditions imposes very rigorous criteria. … This
elucidates why the creation of a truth … is rather rare." Then (p. 491):

> "the `x`'s that compose `C_φ`—all of which differ from `ε` …—cannot have
> the maximal degree of existence. Accordingly, their envelope is not forced
> to have the maximum value `M` … The possibility that there exists an organ
> for the point `φ` is thus real. … some truths are therefore always
> possible."

The Conclusion turns this into an answer to "what is it to live?": "To live is
thus an incorporation into the present under the faithful form of a subject"
(p. 508), which requires that one "become an active element of this body"
(p. 508), that the world "not be atonic" (p. 508), and it ends: "it is ruled
out that it will encounter always and everywhere atonicity, the inefficiency of
the body or the dearth of organs capable of treating its points. … To live is
possible" (p. 513–514).

## Results

* **The order of decreasing generality is right**: 5 ⇒ 4 ⇒ 3 ⇒ 2, and 4 ⇒ 1
  (`organic_active`, `active_consequential`, `consequential_event`,
  `active_notAtonic`), and the chain is strict: for each condition there is a
  world in which all earlier conditions hold and it fails (`Independence`).
* **Under the strict postulate, conditions 3–5 are conditions on the
  transcendental and the point alone** (`consequential_iff_of_strict`,
  `active_iff_of_strict`, `organic_iff_of_strict`): the world is
  inconsequential iff `T` is two-valued, inactive for `φ` iff only `M` affirms
  `φ`, inorganic iff the non-maximal affirmations of `φ` have supremum `M`.
* Condition 3 must exclude the dead: every inexistent element belongs to the
  body (`inexistent_mem_body`).
* **The p. 491 argument fails at both steps.** The first step (no element of
  `C_φ` exists maximally) is Badiou's formula 8, false in general
  (`p491_first_step_false`). The second step (so the envelope is not forced to
  be `M`) is a non sequitur: in the strict world `𝒫({0,1,2})` every element of
  `C_φ` is non-maximal, yet every envelope of `C_φ` exists maximally
  (`p491_second_step_false`).
* **"Some truths are always possible" is false.** A classical world admits a
  truth only if its transcendental is the four-element algebra `𝒫({0,1})`
  (`boolean_treatable_iff`): every other classical world, atomic or not, and
  however rich in points, is inorganic for every point. A world whose
  transcendental is a chain admits a truth iff `M` is not a limit of smaller
  degrees (`linear_treatable_iff`); in the chain `ℕ∪{∞}` no point is ever
  treated (`ENat_no_truth`).
* **Living** (`Lives`): an element lives iff it is an active element of the
  efficacious part of a treated point. Living elements are incorporated,
  differ from the trace and exist (`Lives.mem_body`, `Lives.ne_trace`,
  `Lives.exists`); the trace itself never lives. Under the strict postulate an
  incorporated element lives iff its degree of existence affirms some
  treatable point (`lives_iff_of_strict`): life depends on how intensely one
  appears, not on anything else about one, and life is possible in a world
  iff its transcendental has a treatable point (`life_possible_iff`).
-/

namespace LogicsOfWorlds

namespace BookI

open Appearing

variable {T : Type*} [Order.Frame T] {A : Type*}

/-! ## The five conditions -/

section Conditions

variable (C : BookV.Change T A) (x : BookVI.Point T)

/-- 1. Not atonic: the transcendental has points (Book VI). -/
def NotAtonic (T : Type*) [Order.Frame T] : Prop := Nonempty (BookVI.Point T)

/-- 2. Not stable: the change is an event. -/
def NotStable : Prop := C.IsEvent

/-- 3. Not inconsequential: after the event, the body has an existing element
other than the trace.

**NOTE.** Badiou says "incorporated … over and above `ε` itself". We also ask
that the element exist, because every inexistent is incorporated
(`inexistent_mem_body`): without this clause every world with an inexistent
would count as consequential. -/
def Consequential : Prop :=
  C.IsEvent ∧ ∃ y ∈ body C, y ≠ trace C ∧ C.after.E y ≠ ⊥

/-- 4. Not inactive for `φ`: some element of the body other than `ε` affirms
the point. -/
def Active : Prop := C.IsEvent ∧ (C.after.efficacious (trace C) x.toPointLike).Nonempty

/-- 5. Not inorganic for `φ`: the body treats the point. -/
def Organic : Prop := C.IsEvent ∧ Treats C.after (trace C) x.toPointLike

end Conditions

/-- **Every inexistent is incorporated.** If `Ex = µ` then `Id(x, ε) = µ = Ex`.
So Badiou's body always contains the dead, and condition 3 must exclude
them. -/
theorem inexistent_mem_body (W : Appearing T A) {ε y : A} (hy : W.E y = ⊥) : y ∈ W.body ε := by
  change W.E y = W.Id y ε
  rw [hy]
  exact (le_bot_iff.mp (hy ▸ W.Id_le_E_left y ε)).symm

/-! ### Decreasing generality -/

variable {C : BookV.Change T A} {x : BookVI.Point T}

theorem organic_active (h : Organic C x) : Active C x := ⟨h.1, h.2.1⟩

theorem active_consequential (h : Active C x) : Consequential C := by
  obtain ⟨hev, y, hyb, hyne, hφ⟩ := h
  refine ⟨hev, y, hyb, hyne, fun h0 => x.not_bot ?_⟩
  change x.φ (C.after.E y) at hφ
  rwa [h0] at hφ

theorem consequential_event (h : Consequential C) : NotStable C := h.1

theorem active_notAtonic (_ : Active C x) : NotAtonic T := ⟨x⟩

/-! ### Under the strict postulate, conditions 3–5 depend only on `T` and `φ` -/

theorem consequential_iff_of_strict (h : C.IsEvent) (hS : C.after.StrictMaterialist) :
    Consequential C ↔ ∃ p : T, p ≠ ⊥ ∧ p ≠ ⊤ := by
  have hε := trace_max h
  constructor
  · rintro ⟨-, y, hyb, hyne, hy⟩
    exact ⟨C.after.E y, hy, fun htop => hyne (no_clone_of_strict hS hε y hyb htop)⟩
  · rintro ⟨p, hp0, hp1⟩
    obtain ⟨y, hyE, hyb⟩ := exists_body_elem hS.materialist hε p
    refine ⟨h, y, hyb, ?_, hyE ▸ hp0⟩
    rintro rfl
    exact hp1 (hyE ▸ hε)

theorem active_iff_of_strict (h : C.IsEvent) (hS : C.after.StrictMaterialist) :
    Active C x ↔ ∃ p, p ≠ ⊤ ∧ x.φ p := by
  have hε := trace_max h
  constructor
  · rintro ⟨-, y, hyb, hyne, hφ⟩
    exact ⟨C.after.E y, fun htop => hyne (no_clone_of_strict hS hε y hyb htop), hφ⟩
  · rintro ⟨p, hp, hφ⟩
    obtain ⟨y, hyE, hyb⟩ := exists_body_elem hS.materialist hε p
    refine ⟨h, y, hyb, ?_, ?_⟩
    · rintro rfl
      exact hp (hyE ▸ hε)
    · change x.φ (C.after.E y)
      rwa [hyE]

theorem organic_iff_of_strict (h : C.IsEvent) (hS : C.after.StrictMaterialist) :
    Organic C x ↔ Treatable x.toPointLike :=
  ⟨fun h' => (treats_iff_of_strict hS (trace_max h) _).mp h'.2,
    fun h' => ⟨h, (treats_iff_of_strict hS (trace_max h) _).mpr h'⟩⟩

/-! ## A canonical event over every transcendental

The world before: `T` appearing in itself with `M` and `µ` exchanged. The
world after: `T` appearing in itself (`canonical`). The site is `µ` (which
existed maximally before), the trace is `M` (which inexisted before). This
shows that every nontrivial transcendental carries an event whose
post-evental world obeys the strict postulate. -/

/-- An object in which `x` exists to degree `e x` and `Id(x, y) = e x ∩ e y`. -/
def relabel (e : A → T) : Appearing T A where
  Id x y := e x ⊓ e y
  symm _ _ := inf_comm _ _
  trans _ _ _ := inf_le_inf inf_le_left inf_le_right

open Classical in
/-- Exchange `M` and `µ`. -/
noncomputable def swapTopBot (p : T) : T := if p = ⊤ then ⊥ else if p = ⊥ then ⊤ else p

/-- The canonical event over `T`. -/
noncomputable def canonicalEvent (T : Type*) [Order.Frame T] : BookV.Change T T where
  before := relabel swapTopBot
  after := canonical T
  site := ⊥
  inex := ⊤
  inex_before := by
    change swapTopBot ⊤ ⊓ swapTopBot (⊤ : T) = ⊥
    simp [swapTopBot]

theorem canonicalEvent_isEvent [Nontrivial T] : (canonicalEvent T).IsEvent := by
  rw [BookV.Change.isEvent_iff]
  refine ⟨?_, canonical_E ⊤⟩
  change swapTopBot ⊥ ⊓ swapTopBot (⊥ : T) = ⊤
  simp [swapTopBot, bot_ne_top]

theorem canonicalEvent_strict : (canonicalEvent T).after.StrictMaterialist := canonical_strict

/-! ## Book VI points used in the examples -/

/-- The unique point of the two-valued world. -/
def propPoint : BookVI.Point Prop where
  φ p := p
  map_inf _ _ := Iff.rfl
  map_sSup S := by rw [sSup_Prop_eq]
  surj := ⟨⟨True, trivial⟩, ⟨False, id⟩⟩

/-- The point "contains `0`" of `𝒫({0,1,2})`. -/
def powersetPoint : BookVI.Point (Set (Fin 3)) where
  φ p := (0 : Fin 3) ∈ p
  map_inf _ _ := Iff.rfl
  map_sSup S := by
    change (0 : Fin 3) ∈ ⋃₀ S ↔ _
    simp only [Set.mem_sUnion]
  surj := ⟨⟨Set.univ, Set.mem_univ _⟩, ⟨∅, fun h => h⟩⟩

theorem powersetPoint_toPointLike : powersetPoint.toPointLike = Powerset3.P := rfl

/-- The point "at least `1`" of the chain `0 < 1 < 2`. -/
def chainPoint : BookVI.Point (Fin 3) where
  φ p := 1 ≤ p
  map_inf p q := by
    change 1 ≤ min p q ↔ 1 ≤ p ∧ 1 ≤ q
    exact le_min_iff
  map_sSup S := by
    constructor
    · intro h
      by_contra hne
      push Not at hne
      have : sSup S ≤ 0 := sSup_le fun b hb => by
        have := hne b hb
        change b.val ≤ 0
        have : b.val < 1 := this
        omega
      exact absurd (h.trans this) (by decide)
    · rintro ⟨p, hp, h1⟩
      exact h1.trans (le_sSup hp)
  surj := ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩

theorem chainPoint_toPointLike : chainPoint.toPointLike = Chain3.P := rfl

/-! ## Independence: each condition can fail while all earlier ones hold -/

namespace Independence

/-- A transcendental with a degree strictly between `µ` and `M` is not
two-valued. An atonic nontrivial transcendental always has one, because the
two-valued algebra has a point (`φ(p) = (p ≠ µ)`). -/
theorem exists_mid_of_atonic [Nontrivial T] (hA : IsEmpty (BookVI.Point T)) :
    ∃ p : T, p ≠ ⊥ ∧ p ≠ ⊤ := by
  by_contra hno
  push Not at hno
  apply hA.false
  exact {
    φ := fun p => p ≠ ⊥
    map_inf := fun p q => by
      rcases eq_or_ne p ⊥ with rfl | hp
      · simp
      rcases eq_or_ne q ⊥ with rfl | hq
      · simp
      rw [hno p hp, hno q hq, inf_idem]
      exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
    map_sSup := fun S => by
      rw [Ne, sSup_eq_bot]
      push Not
      rfl
    surj := ⟨⟨⊤, top_ne_bot⟩, ⟨⊥, fun h => h rfl⟩⟩ }

/-- **Fails 1 only**: Badiou's atonic world (`BookVI.Tree.World`, the regular
degrees of the binary tree) carries an event with a consequential body, but has
no points. -/
theorem fails_atonic :
    ¬ NotAtonic BookVI.Tree.World ∧ NotStable (canonicalEvent BookVI.Tree.World) ∧
      Consequential (canonicalEvent BookVI.Tree.World) := by
  have : Nontrivial BookVI.Tree.World := ⟨⟨⊤, ⊥, BookVI.Tree.nontrivial⟩⟩
  have hev := canonicalEvent_isEvent (T := BookVI.Tree.World)
  refine ⟨fun ⟨x⟩ => BookVI.Tree.atonic.false x, hev, ?_⟩
  exact (consequential_iff_of_strict hev canonicalEvent_strict).mpr
    (exists_mid_of_atonic BookVI.Tree.atonic)

/-- A change with no event: the two-valued world stays as it is. -/
def stableChange : BookV.Change Prop Prop where
  before := canonical Prop
  after := canonical Prop
  site := True
  inex := False
  inex_before := canonical_E (T := Prop) False

/-- **Fails 2 only**: the two-valued world has a point, but this change is
not an event. -/
theorem fails_stable : NotAtonic Prop ∧ ¬ NotStable stableChange := by
  refine ⟨⟨propPoint⟩, fun h => ?_⟩
  have := h.absolutizes
  change (False ⊓ False : Prop) = ⊤ at this
  simp at this

/-- **Fails 3 only**: in the two-valued world there is an event, but its body
is inconsequential, since there is no degree between `µ` and `M`. -/
theorem fails_inconsequential :
    NotAtonic Prop ∧ NotStable (canonicalEvent Prop) ∧ ¬ Consequential (canonicalEvent Prop) := by
  have hev := canonicalEvent_isEvent (T := Prop)
  refine ⟨⟨propPoint⟩, hev, fun h => ?_⟩
  obtain ⟨p, hp0, hp1⟩ := (consequential_iff_of_strict hev canonicalEvent_strict).mp h
  by_cases hp : p
  · exact hp1 (eq_true hp)
  · exact hp0 (eq_false hp)

/-- **Fails 4 only**: in the chain `0 < 1 < 2` with the point "is the degree
maximal?", the body is consequential but nothing other than `ε` decides the
point. -/
theorem fails_inactive :
    NotStable (canonicalEvent (Fin 3)) ∧ Consequential (canonicalEvent (Fin 3)) ∧
      ¬ Active (canonicalEvent (Fin 3)) BookVI.Chain3.top := by
  have hev := canonicalEvent_isEvent (T := Fin 3)
  refine ⟨hev, (consequential_iff_of_strict hev canonicalEvent_strict).mpr
    ⟨1, by decide, by rw [Chain3.top_eq]; decide⟩, fun h => ?_⟩
  obtain ⟨p, hp, hφ⟩ := (active_iff_of_strict hev canonicalEvent_strict).mp h
  exact hp (hφ.trans BookVI.Chain3.two_eq_top)

/-- **Fails 5 only**: in `𝒫({0,1,2})` with the point "contains 0", the body
is active (`{0}` decides the point), but inorganic. -/
theorem fails_inorganic :
    Active (canonicalEvent (Set (Fin 3))) powersetPoint ∧
      ¬ Organic (canonicalEvent (Set (Fin 3))) powersetPoint := by
  have hev := canonicalEvent_isEvent (T := Set (Fin 3))
  refine ⟨(active_iff_of_strict hev canonicalEvent_strict).mpr ⟨{0}, fun h => ?_, rfl⟩,
    fun h => ?_⟩
  · have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Set.mem_univ _
    simp at this
  · have := (organic_iff_of_strict hev canonicalEvent_strict).mp h
    rw [powersetPoint_toPointLike] at this
    exact Powerset3.not_treatable this

/-- **All five hold**: in the chain `0 < 1 < 2` the point "at least 1" is
treated. -/
theorem all_hold : Organic (canonicalEvent (Fin 3)) chainPoint := by
  have hev := canonicalEvent_isEvent (T := Fin 3)
  rw [organic_iff_of_strict hev canonicalEvent_strict, chainPoint_toPointLike]
  exact Chain3.treatable

end Independence

/-! ## The argument of p. 491 -/

/-- First step, "the `x`'s that compose `C_φ` … cannot have the maximal degree
of existence": false in general (it is formula 8, Finding 17). In the
three-element object of `BodyCounterexample`, `1` is in the efficacious part
of the identity point and exists maximally. It holds under the strict
postulate (`no_clone_of_strict`). -/
theorem p491_first_step_false :
    (1 : Fin 3) ∈ Counterexample.W.efficacious 0 BodyCounterexample.idPoint ∧
      Counterexample.W.E 1 = ⊤ :=
  ⟨BodyCounterexample.one_mem_eff, BodyCounterexample.formula8_false.2.2.2⟩

/-- Second step, "accordingly, their envelope is not forced to have the
maximum value `M`": a non sequitur. In the strict world `𝒫({0,1,2})` with the
point "contains 0", no element of the efficacious part exists maximally, yet
every envelope of the efficacious part does. -/
theorem p491_second_step_false :
    (∀ y ∈ (canonical (Set (Fin 3))).efficacious ⊤ Powerset3.P,
        (canonical (Set (Fin 3))).E y ≠ ⊤) ∧
      ∀ e, (canonical (Set (Fin 3))).IsEnvelope
        ((canonical (Set (Fin 3))).efficacious ⊤ Powerset3.P) e →
        (canonical (Set (Fin 3))).E e = ⊤ := by
  refine ⟨fun y hy hE => hy.2.1 ?_, fun e he => ?_⟩
  · rw [canonical_E] at hE
    exact hE
  · have hmem : ∀ p : Set (Fin 3), p ≠ ⊤ → (0 : Fin 3) ∈ p →
        p ∈ (canonical (Set (Fin 3))).efficacious ⊤ Powerset3.P := fun p hp h0 =>
      ⟨by
        change (canonical (Set (Fin 3))).E p = p ⊓ ⊤
        rw [canonical_E, inf_top_eq], hp, by rw [canonical_E]; exact h0⟩
    have hle : ∀ p : Set (Fin 3), p ≠ ⊤ → (0 : Fin 3) ∈ p → p ≤ (canonical _).E e :=
      fun p hp h0 => by
        have := E_le_of_le (he.1 p (hmem p hp h0))
        rwa [canonical_E] at this
    have h01 : ({0, 1} : Set (Fin 3)) ≠ ⊤ := fun h => by
      have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ Set.mem_univ _
      simp at this
    have h02 : ({0, 2} : Set (Fin 3)) ≠ ⊤ := fun h => by
      have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ Set.mem_univ _
      simp at this
    apply top_le_iff.mp
    calc (⊤ : Set (Fin 3)) = {0, 1} ⊔ {0, 2} := by
          ext i
          fin_cases i <;> simp
      _ ≤ _ := sup_le (hle _ h01 (by simp)) (hle _ h02 (by simp))

/-! ## "Some truths are always possible": classical worlds -/

section Boolean

variable {B : Type*} [CompleteBooleanAlgebra B]

/-- **In a classical world, a point is treatable only if the transcendental
is the four-element algebra.** If `φ` is a Book VI point of a complete Boolean
algebra and is treatable, then there is an `a ∉ {µ, M}` such that every degree
is one of `µ, a, ¬a, M`. -/
theorem boolean_four_of_treatable (x : BookVI.Point B) (h : Treatable x.toPointLike) :
    ∃ a : B, a ≠ ⊥ ∧ a ≠ ⊤ ∧ ∀ r, r = ⊥ ∨ r = a ∨ r = aᶜ ∨ r = ⊤ := by
  obtain ⟨⟨p₀, hp₀, hφ₀⟩, hs⟩ := h
  set s := affSup x.toPointLike with hs_def
  have hbelow : ∀ r, r ≠ ⊤ → x.φ r → r ≤ s := fun r hr hφ => le_sSup ⟨hr, hφ⟩
  have hφs : x.φ s := x.mono (hbelow p₀ hp₀ hφ₀) hφ₀
  have top_of : sᶜ ≤ s → s = ⊤ := fun h1 => by
    rw [← sup_eq_left.mpr h1, sup_compl_eq_top]
  -- `s` is an atom.
  have hatom : ∀ q, q ≤ s → q = ⊥ ∨ q = s := by
    intro q hq
    have hsplit : s = q ⊔ (s ⊓ qᶜ) := by
      rw [sup_inf_left, sup_compl_eq_top, inf_top_eq, sup_eq_right.mpr hq]
    rcases (x.map_sup q (s ⊓ qᶜ)).mp (hsplit ▸ hφs) with hq' | hq'
    · -- `φ(q)`: then `q ⊔ ¬s` is affirmed; it cannot be below `s`, so it is `M`.
      right
      have ht : x.φ (q ⊔ sᶜ) := x.mono le_sup_left hq'
      by_cases htop : q ⊔ sᶜ = ⊤
      · have : s ⊓ qᶜ = ⊥ := by
          have := congrArg compl htop
          rwa [compl_sup, compl_compl, compl_top, inf_comm] at this
        rw [hsplit, this, sup_bot_eq]
      · have h1 : sᶜ ≤ s := le_sup_right.trans (hbelow _ htop ht)
        exact absurd (top_of h1) hs
    · -- `φ(s ∩ ¬q)`: then `s ∩ ¬q = s` by the same argument, so `q = µ`.
      left
      have ht : x.φ ((s ⊓ qᶜ) ⊔ sᶜ) := x.mono le_sup_left hq'
      by_cases htop : (s ⊓ qᶜ) ⊔ sᶜ = ⊤
      · have : s ⊓ q = ⊥ := by
          have := congrArg compl htop
          rw [compl_sup, compl_compl, compl_top, compl_inf, compl_compl, inf_sup_right,
            compl_inf_self, bot_sup_eq, inf_comm] at this
          exact this
        exact le_bot_iff.mp (this ▸ le_inf hq le_rfl)
      · have h1 : sᶜ ≤ s := le_sup_right.trans (hbelow _ htop ht)
        exact absurd (top_of h1) hs
  -- `¬s` is an atom.
  have hcatom : ∀ q, q ≤ sᶜ → q = ⊥ ∨ q = sᶜ := by
    intro q hq
    by_cases htop : s ⊔ q = ⊤
    · right
      apply le_antisymm hq
      calc sᶜ = sᶜ ⊓ (s ⊔ q) := by rw [htop, inf_top_eq]
        _ = sᶜ ⊓ q := by rw [inf_sup_left, compl_inf_self, bot_sup_eq]
        _ ≤ q := inf_le_right
    · left
      have : q ≤ s := le_sup_right.trans (hbelow _ htop (x.mono le_sup_left hφs))
      exact le_bot_iff.mp (by
        calc q ≤ s ⊓ sᶜ := le_inf this hq
          _ = ⊥ := inf_compl_self s)
  refine ⟨s, fun h0 => x.not_bot (h0 ▸ hφs), hs, fun r => ?_⟩
  have hr : r = (r ⊓ s) ⊔ (r ⊓ sᶜ) := by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  rcases hatom (r ⊓ s) inf_le_right with h1 | h1 <;>
    rcases hcatom (r ⊓ sᶜ) inf_le_right with h2 | h2
  · left; rw [hr, h1, h2, sup_bot_eq]
  · right; right; left; rw [hr, h1, h2, bot_sup_eq]
  · right; left; rw [hr, h1, h2, sup_bot_eq]
  · right; right; right; rw [hr, h1, h2, sup_compl_eq_top]

/-- Conversely, the four-element algebra has a treatable point. -/
theorem boolean_treatable_of_four {a : B} (ha0 : a ≠ ⊥) (ha1 : a ≠ ⊤)
    (h4 : ∀ r, r = ⊥ ∨ r = a ∨ r = aᶜ ∨ r = ⊤) :
    ∃ x : BookVI.Point B, Treatable x.toPointLike := by
  have hac : ¬ a ≤ aᶜ := fun h => ha0 (by rw [← inf_eq_left.mpr h, inf_compl_self])
  have key : ∀ r, a ≤ r ↔ r = a ∨ r = ⊤ := by
    intro r
    rcases h4 r with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd (le_bot_iff.mp h) ha0, by rintro (h | h) <;> simp_all⟩
    · simp
    · refine ⟨fun h => absurd h hac, ?_⟩
      rintro (h | h)
      · exact absurd (show a ≤ aᶜ by rw [h]) hac
      · rw [h]; exact le_top
    · simp
  let x : BookVI.Point B :=
    { φ := fun r => a ≤ r
      map_inf := fun p q => le_inf_iff
      map_sSup := fun S => by
        constructor
        · intro h
          by_contra hne
          push Not at hne
          have hle : sSup S ≤ aᶜ := sSup_le fun b hb => by
            rcases h4 b with rfl | rfl | rfl | rfl
            · exact bot_le
            · exact absurd le_rfl (hne _ hb)
            · exact le_rfl
            · exact absurd le_top (hne _ hb)
          exact hac (h.trans hle)
        · rintro ⟨p, hp, h⟩
          exact h.trans (le_sSup hp)
      surj := ⟨⟨⊤, le_top⟩, ⟨⊥, fun h => ha0 (le_bot_iff.mp h)⟩⟩ }
  refine ⟨x, ⟨a, ha1, le_rfl⟩, ?_⟩
  have hset : {p | p ≠ ⊤ ∧ x.toPointLike.φ p} = {a} := by
    ext p
    change p ≠ ⊤ ∧ a ≤ p ↔ p = a
    rw [key]
    constructor
    · rintro ⟨hp, h | h⟩
      · exact h
      · exact absurd h hp
    · rintro rfl
      exact ⟨ha1, Or.inl rfl⟩
  rw [affSup, hset, sSup_singleton]
  exact ha1

/-- **A classical world admits a truth iff it is the four-element world.** -/
theorem boolean_treatable_iff :
    (∃ x : BookVI.Point B, Treatable x.toPointLike) ↔
      ∃ a : B, a ≠ ⊥ ∧ a ≠ ⊤ ∧ ∀ r, r = ⊥ ∨ r = a ∨ r = aᶜ ∨ r = ⊤ :=
  ⟨fun ⟨x, hx⟩ => boolean_four_of_treatable x hx,
    fun ⟨_, ha0, ha1, h4⟩ => boolean_treatable_of_four ha0 ha1 h4⟩

end Boolean

/-! ## Linear worlds -/

/-- **In a world whose transcendental is a chain, a point is treatable iff
some non-maximal degree affirms it and `M` is not the supremum of the
degrees below it.** So truths are possible only if the maximum is isolated
from below. -/
theorem linear_treatable_iff {L : Type*} [CompleteLinearOrder L] (P : PointLike L) :
    Treatable P ↔ (∃ p, p ≠ ⊤ ∧ P.φ p) ∧ sSup (Set.Iio (⊤ : L)) ≠ ⊤ := by
  constructor
  · rintro ⟨⟨p₀, hp₀, hφ₀⟩, hs⟩
    refine ⟨⟨p₀, hp₀, hφ₀⟩, fun h => hs ?_⟩
    apply top_le_iff.mp
    rw [← h]
    refine sSup_le fun q hq => ?_
    rcases le_total q p₀ with hqp | hpq
    · exact hqp.trans (le_sSup ⟨hp₀, hφ₀⟩)
    · exact le_sSup ⟨hq.ne, P.mono hpq hφ₀⟩
  · rintro ⟨hex, hs⟩
    have hle : affSup P ≤ sSup (Set.Iio ⊤) := sSup_le_sSup fun p hp => lt_top_iff_ne_top.mpr hp.1
    refine ⟨hex, fun h => hs ?_⟩
    rw [h] at hle
    exact top_le_iff.mp hle

/-- In `ℕ ∪ {∞}` the maximum is a limit, so no point is ever treated: no
strict post-evental body over this transcendental treats anything. -/
theorem ENat_no_truth (P : PointLike ℕ∞) : ¬ Treatable P := by
  rw [linear_treatable_iff]
  rintro ⟨-, hs⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hs
  have : ((m + 1 : ℕ) : ℕ∞) ≤ sSup (Set.Iio ⊤) := le_sSup (ENat.natCast_lt_top _)
  rw [← hm] at this
  exact absurd (ENat.natCast_le_natCast.mp this) (by omega)

/-! ## What is it to live? -/

/-- An element **lives** if it is an active element of the body for a point
the body treats: "To live is thus an incorporation into the present under the
faithful form of a subject" (p. 508); "It is necessary to enter into its
composition, to become an active element of this body" (p. 508). -/
def Lives (W : Appearing T A) (ε y : A) : Prop :=
  ∃ x : BookVI.Point T, Treats W ε x.toPointLike ∧ y ∈ W.efficacious ε x.toPointLike

variable {W : Appearing T A} {ε y : A}

theorem Lives.mem_body (h : Lives W ε y) : y ∈ W.body ε := by
  obtain ⟨_, _, hy⟩ := h
  exact hy.1

/-- The trace itself does not live: it is excluded from every efficacious
part ("an indifferent efficacy", p. 488). -/
theorem Lives.ne_trace (h : Lives W ε y) : y ≠ ε := by
  obtain ⟨_, _, hy⟩ := h
  exact hy.2.1

/-- The living exist: the dead are incorporated (`inexistent_mem_body`) but do
not live. -/
theorem Lives.exists (h : Lives W ε y) : W.E y ≠ ⊥ := by
  obtain ⟨x, -, hy⟩ := h
  intro h0
  have := hy.2.2
  change x.φ (W.E y) at this
  rw [h0] at this
  exact x.not_bot this

/-- **Under the strict postulate, whether an incorporated element lives
depends only on its degree of existence.** -/
theorem lives_iff_of_strict (hS : W.StrictMaterialist) (hε : W.E ε = ⊤) :
    Lives W ε y ↔ y ∈ W.body ε ∧ y ≠ ε ∧
      ∃ x : BookVI.Point T, Treatable x.toPointLike ∧ x.φ (W.E y) := by
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨hy.1, hy.2.1, x, (treats_iff_of_strict hS hε _).mp hx, hy.2.2⟩
  · rintro ⟨hb, hne, x, hx, hφ⟩
    exact ⟨x, (treats_iff_of_strict hS hε _).mpr hx, hb, hne, hφ⟩

/-- **Life is possible in a strict post-evental world iff its transcendental
has a treatable point.** -/
theorem life_possible_iff (hS : W.StrictMaterialist) (hε : W.E ε = ⊤) :
    (∃ y, Lives W ε y) ↔ ∃ x : BookVI.Point T, Treatable x.toPointLike := by
  constructor
  · rintro ⟨y, x, hx, -⟩
    exact ⟨x, (treats_iff_of_strict hS hε _).mp hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (treats_iff_of_strict hS hε _).mpr hx |>.1
    exact ⟨y, x, (treats_iff_of_strict hS hε _).mpr hx, hy⟩

/-- In a classical world other than the four-element one, nobody lives. -/
theorem classical_nobody_lives {B : Type*} [CompleteBooleanAlgebra B] {W : Appearing B A}
    {ε : A} (hS : W.StrictMaterialist) (hε : W.E ε = ⊤)
    (hnot4 : ¬ ∃ a : B, a ≠ ⊥ ∧ a ≠ ⊤ ∧ ∀ r, r = ⊥ ∨ r = a ∨ r = aᶜ ∨ r = ⊤) :
    ∀ y, ¬ Lives W ε y := fun y hy =>
  hnot4 (boolean_treatable_iff.mp ((life_possible_iff hS hε).mp ⟨y, hy⟩))

/-- In the chain `0 < 1 < 2`, after the canonical event, the element of degree
`1` lives. -/
theorem chain_one_lives : Lives (canonicalEvent (Fin 3)).after ⊤ 1 := by
  have hε : (canonicalEvent (Fin 3)).after.E ⊤ = ⊤ := canonical_E _
  rw [lives_iff_of_strict canonicalEvent_strict hε]
  refine ⟨?_, by rw [Chain3.top_eq]; decide, chainPoint, ?_, ?_⟩
  · change (canonical (Fin 3)).E 1 = 1 ⊓ ⊤
    rw [canonical_E, inf_top_eq]
  · rw [chainPoint_toPointLike]; exact Chain3.treatable
  · change 1 ≤ (canonical (Fin 3)).E 1
    rw [canonical_E]

end BookI

end LogicsOfWorlds
