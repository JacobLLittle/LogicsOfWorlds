import LogicsOfWorlds.BookI.Conditions
import LogicsOfWorlds.WorldTopos

/-!
# Splitting the postulate of materialism, and what Book I needs of each half

Veilahti ("Alain Badiou's Mistake: Two Postulates of Dialectical Materialism", arXiv:1301.1203)
argues that the postulate of materialism bundles two assumptions: a *weak* one, that the world
is a Grothendieck topos over the sets, and an *atomistic* one, that the subobjects of `1`
generate it, so that the topos is localic. Both are statements about the category of worlds.
For Badiou's own format, sets `A` indexed by a frame `T` by a function `Id`, both hold
automatically: the objects are `T`-sets, and an arrow is determined by what it does to atoms
(`World.hom_ext_atoms`). So Veilahti's split cannot be tested *inside* the library: the format is
the strong postulate. What can be tested is the postulate "every atom is real" itself, which has
two halves at the level of objects, and Badiou's own text separates them (pp. 250 to 251):

* **existence** (`Materialist`): every atom is prescribed by *some* element, the half that builds
  the restrictions `a ⌠ p` and the envelopes (`Localizes`, `Envelopes`);
* **uniqueness** (`Separated`): an atom is prescribed by *at most* one element, so elements are
  nothing over and above their atoms. This is what p. 251 denies and what the proofs use.

Together they are the strict postulate (`strictMaterialist_iff`). This file runs Book I against
each half.

## Results

* **Book I's dependence on uniqueness is one bit** (`treats_iff_of_materialist`): under existence
  alone, the body treats the point `φ` iff `φ` is treatable *and* the trace has no clone in its
  body (`NoClone`, which is Badiou's formula 8 at `ε`, and is the injectivity of `atomOf` at
  `ε`: `noClone_iff`).
* **Repairing `x ≠ ε` to "prescribes another atom" removes uniqueness altogether**
  (`treatsR_iff`): with the efficacious part read up to atoms, the body treats `φ` iff `φ` is
  treatable, from existence alone; and the proof uses existence only in two places, the
  restriction of the trace (`Localizes`) and the envelope of the efficacious part (`Envelopes`).
* **Clones are fake bodies** (`organic_iff_of_materialist`, `active_iff_of_materialist`,
  `consequential_iff_of_materialist`): a clone of `ε` counts as an incorporated element that
  affirms every point, so conditions 3 and 4 hold trivially, but its envelope exists maximally,
  so condition 5 fails. The present of an event is either the set of treatable points or empty
  (`present_dichotomy`).
* **Treating is not invariant under isomorphism of worlds** (`thickenIso`,
  `doubled_chain`): doubling every element of an object gives an isomorphic object of the world
  in which nothing is treated.
* **Without existence the body matters, in both directions** (`treated_not_treatable`,
  `treatable_not_treated`): a truncated body treats a point no materialist body can treat,
  and a body of one element treats nothing in a world that has a truth.
* **The negative results of Book I need almost nothing**: `treatable_of_treats_of_localizes`
  asks only that the trace be restrictable to every degree, and with it `not_lives_of_localizes`
  and `classical_nobody_lives_of_localizes` weaken the strict postulate of `TruthWorlds` and
  `Conditions` to that.
-/

namespace LogicsOfWorlds

namespace Appearing

variable {T : Type*} [Order.Frame T] {A : Type*} (W : Appearing T A) (ε : A)

/-- The uniqueness half of the postulate: elements that prescribe the same atom are equal
(p. 250, "a single `a`"; denied on p. 251). -/
def Separated : Prop := ∀ a b : A, W.atomOf a = W.atomOf b → a = b

/-- The strict postulate is the existence half together with the uniqueness half. -/
theorem strictMaterialist_iff : W.StrictMaterialist ↔ W.Materialist ∧ W.Separated := by
  constructor
  · exact fun h => ⟨h.materialist, fun a b hab => W.strict_injective h hab⟩
  · rintro ⟨hM, hS⟩ α hα
    obtain ⟨a, ha⟩ := hM α hα
    exact ⟨a, ha, fun b hb => hS b a (hb.symm.trans ha)⟩

/-- The trace has no clone in its body: an incorporated element of maximal existence is `ε`
itself. This is Badiou's formula 8 (p. 487) at `ε`, false in general
(`BodyCounterexample.formula8_false`). -/
def NoClone : Prop := ∀ x ∈ W.body ε, W.E x = ⊤ → x = ε

/-- The restriction half of existence at `ε`: the localization of `ε` to every degree is
realized by an element. -/
def Localizes : Prop := ∀ p : T, ∃ b, ∀ x, W.Id b x = W.Id ε x ⊓ p

/-- The gluing half of existence inside the body of `ε`: every part of the body has an envelope
whose existence is the supremum of the existences of the part. -/
def Envelopes : Prop :=
  ∀ B ⊆ W.body ε, ∃ e, W.IsEnvelope B e ∧ W.E e = ⨆ b ∈ B, W.E b

/-- The efficacious part with "differs from `ε`" read up to atoms. -/
def efficaciousR (P : PointLike T) : Set A :=
  {x | x ∈ W.body ε ∧ W.atomOf x ≠ W.atomOf ε ∧ P.φ (W.E x)}

/-- Treating a point, with the efficacious part read up to atoms. -/
def TreatsR (P : PointLike T) : Prop :=
  (W.efficaciousR ε P).Nonempty ∧
    ∃ e, W.IsEnvelope (W.efficaciousR ε P) e ∧ W.atomOf e ≠ W.atomOf ε

variable {W ε}

theorem Separated.noClone (h : W.Separated) (hε : W.E ε = ⊤) : W.NoClone ε :=
  fun x hx hEx => h x ε (W.body_max_atom hε hx hEx)

/-- No clone of the trace is the injectivity of `atomOf` at the trace. -/
theorem noClone_iff (hε : W.E ε = ⊤) :
    W.NoClone ε ↔ ∀ x, W.atomOf x = W.atomOf ε → x = ε := by
  constructor
  · intro h x hx
    have h2 := (W.P2 x ε).mp hx
    have hEx : W.E x = ⊤ := h2.1.trans (h2.2.symm.trans hε)
    exact h x (by change W.E x = W.Id x ε; exact h2.1) hEx
  · intro h x hx hEx
    exact h x (W.body_max_atom hε hx hEx)

theorem Materialist.localizes (hM : W.Materialist) (ε : A) : W.Localizes ε :=
  fun p => W.exists_loc_element hM ε p

theorem Materialist.envelopes (hM : W.Materialist) (ε : A) : W.Envelopes ε := by
  intro B hB
  obtain ⟨e, hup, hleast, hE⟩ :=
    W.P7 hM (B := B) fun b hb b' hb' => W.body_compat (hB hb) (hB hb')
  exact ⟨e, ⟨hup, hleast⟩, hE⟩

/-- A clone of the trace: an incorporated element of maximal existence other than `ε`. -/
theorem exists_clone_of_not_noClone (h : ¬ W.NoClone ε) :
    ∃ y ∈ W.body ε, W.E y = ⊤ ∧ y ≠ ε := by
  by_contra hcon
  apply h
  intro y hy hE
  by_contra hne
  exact hcon ⟨y, hy, hE, hne⟩

/-- Inside the body of a trace that exists maximally, "prescribes another atom than `ε`" is
"does not exist maximally". -/
theorem atom_ne_iff {x : A} (hε : W.E ε = ⊤) (hx : x ∈ W.body ε) :
    W.atomOf x ≠ W.atomOf ε ↔ W.E x ≠ ⊤ := by
  constructor
  · intro h hE
    exact h (W.body_max_atom hε hx hE)
  · intro h hat
    apply h
    have h2 := (W.P2 x ε).mp hat
    exact h2.1.trans (h2.2.symm.trans hε)

end Appearing

namespace BookI

open Appearing

variable {T : Type*} [Order.Frame T] {A : Type*} {W : Appearing T A} {ε : A}

/-! ## The body contains every degree: only restriction is needed -/

/-- **Restriction is all `exists_body_elem` uses**: if the localizations of the trace are
realized, the body contains an element of every degree. -/
theorem exists_body_elem_of_localizes (hL : W.Localizes ε) (hε : W.E ε = ⊤) (p : T) :
    ∃ x, W.E x = p ∧ x ∈ W.body ε := by
  obtain ⟨b, hb⟩ := hL p
  have h1 : W.Id b ε = p := by
    rw [hb]
    change W.E ε ⊓ p = p
    rw [hε, top_inf_eq]
  have h2 : W.E b = p := by
    apply le_antisymm
    · change W.Id b b ≤ p
      rw [hb]
      exact inf_le_right
    · exact h1 ▸ W.Id_le_E_left b ε
  exact ⟨b, h2, h2.trans h1.symm⟩

/-! ## Treating a point up to atoms -/

theorem efficacious_eq_of_noClone (hε : W.E ε = ⊤) (hnc : W.NoClone ε) (P : PointLike T) :
    W.efficacious ε P = W.efficaciousR ε P := by
  ext x
  constructor
  · rintro ⟨hb, hne, hφ⟩
    refine ⟨hb, fun hat => hne (hnc x hb ?_), hφ⟩
    have h2 := (W.P2 x ε).mp hat
    exact h2.1.trans (h2.2.symm.trans hε)
  · rintro ⟨hb, hat, hφ⟩
    exact ⟨hb, fun h => hat (congrArg W.atomOf h), hφ⟩

/-- **A body that treats a point has no clone of the trace.** A clone is an incorporated element
affirming every point, so the envelope of the efficacious part exists maximally and prescribes
the atom of `ε`. This needs no postulate. -/
theorem noClone_of_treats (hε : W.E ε = ⊤) {P : PointLike T} (h : Treats W ε P) :
    W.NoClone ε := by
  intro x hx hEx
  by_contra hne
  obtain ⟨-, e, he, hatom⟩ := h
  have hxe : x ∈ W.efficacious ε P := ⟨hx, hne, by rw [hEx]; exact P.top⟩
  have hEE : W.E x ≤ W.E e := E_le_of_le (he.1 x hxe)
  exact hatom (W.body_max_atom hε (W.envelope_mem_body P he) (top_le_iff.mp (hEx ▸ hEE)))

/-- **A clone of the trace makes every point untreated.** -/
theorem not_treats_of_clone (hε : W.E ε = ⊤) {x : A} (hx : x ∈ W.body ε) (hEx : W.E x = ⊤)
    (hne : x ≠ ε) (P : PointLike T) : ¬ Treats W ε P :=
  fun h => hne (noClone_of_treats hε h x hx hEx)

/-- Treating up to atoms is treating, once the trace has no clone. (No postulate.) -/
theorem treats_iff_treatsR_and_noClone (hε : W.E ε = ⊤) (P : PointLike T) :
    Treats W ε P ↔ W.TreatsR ε P ∧ W.NoClone ε := by
  constructor
  · intro h
    have hnc := noClone_of_treats hε h
    have heq := efficacious_eq_of_noClone hε hnc P
    refine ⟨?_, hnc⟩
    unfold Treats Appearing.TreatsPoint at h
    unfold Appearing.TreatsR
    rw [heq] at h
    exact h
  · rintro ⟨h, hnc⟩
    have heq := efficacious_eq_of_noClone hε hnc P
    unfold Treats Appearing.TreatsPoint
    unfold Appearing.TreatsR at h
    rw [heq]
    exact h

/-- **Treating up to atoms needs only the restriction of the trace.** -/
theorem treatable_of_treatsR (hL : W.Localizes ε) (hε : W.E ε = ⊤) {P : PointLike T}
    (h : W.TreatsR ε P) : Treatable P := by
  obtain ⟨⟨x, hx⟩, e, he, hatom⟩ := h
  have hEe : ∀ y ∈ W.efficaciousR ε P, W.E y ≤ W.E e := fun y hy => E_le_of_le (he.1 y hy)
  have heb : e ∈ W.body ε := he.2 ε fun _ hb => hb.1
  have hmax : W.E e ≠ ⊤ := fun htop => hatom (W.body_max_atom hε heb htop)
  refine ⟨⟨W.E x, fun htop => hmax (top_le_iff.mp (htop ▸ hEe x hx)), hx.2.2⟩, fun hs => hmax ?_⟩
  apply top_le_iff.mp
  rw [← hs]
  refine sSup_le fun p ⟨hp, hφ⟩ => ?_
  obtain ⟨y, hyE, hyb⟩ := exists_body_elem_of_localizes hL hε p
  have hy : y ∈ W.efficaciousR ε P :=
    ⟨hyb, (W.atom_ne_iff hε hyb).mpr (hyE ▸ hp), by rw [hyE]; exact hφ⟩
  exact hyE ▸ hEe y hy

/-- **A treatable point is treated up to atoms, given restriction and gluing.** -/
theorem treatsR_of_treatable (hL : W.Localizes ε) (hG : W.Envelopes ε) (hε : W.E ε = ⊤)
    {P : PointLike T} (h : Treatable P) : W.TreatsR ε P := by
  obtain ⟨⟨p, hp, hφ⟩, hs⟩ := h
  obtain ⟨y, hyE, hyb⟩ := exists_body_elem_of_localizes hL hε p
  have hy : y ∈ W.efficaciousR ε P :=
    ⟨hyb, (W.atom_ne_iff hε hyb).mpr (hyE ▸ hp), by rw [hyE]; exact hφ⟩
  obtain ⟨e, he, hEe⟩ := hG (W.efficaciousR ε P) fun b hb => hb.1
  refine ⟨⟨y, hy⟩, e, he, fun hat => hs ?_⟩
  have h1 : W.Id e ε = ⊤ := by
    have := congrFun hat ε
    change W.Id e ε = W.Id ε ε at this
    rw [this]
    exact hε
  have h2 : W.E e = ⊤ := top_le_iff.mp (h1 ▸ W.Id_le_E_left e ε)
  apply top_le_iff.mp
  rw [← h2, hEe]
  refine iSup₂_le fun b hb => ?_
  exact le_sSup ⟨(W.atom_ne_iff hε hb.1).mp hb.2.1, hb.2.2⟩

/-- **Up to atoms, existence alone makes the body irrelevant**: the body treats `φ` iff `φ` is
treatable, a condition on the transcendental and the point. -/
theorem treatsR_iff (hL : W.Localizes ε) (hG : W.Envelopes ε) (hε : W.E ε = ⊤)
    (P : PointLike T) : W.TreatsR ε P ↔ Treatable P :=
  ⟨treatable_of_treatsR hL hε, treatsR_of_treatable hL hG hε⟩

/-- **Under existence alone, the body treats a point iff the point is treatable and the trace has
no clone.** The strict postulate (`treats_iff_of_strict`) is the case where uniqueness supplies
the second condition. -/
theorem treats_iff_of_materialist (hM : W.Materialist) (hε : W.E ε = ⊤) (P : PointLike T) :
    Treats W ε P ↔ Treatable P ∧ W.NoClone ε := by
  rw [treats_iff_treatsR_and_noClone hε P, treatsR_iff (hM.localizes ε) (hM.envelopes ε) hε]

/-- Existence plus uniqueness at the trace recovers `treats_iff_of_strict`. -/
theorem treats_iff_of_separated (hM : W.Materialist) (hS : W.Separated) (hε : W.E ε = ⊤)
    (P : PointLike T) : Treats W ε P ↔ Treatable P := by
  rw [treats_iff_of_materialist hM hε P]
  exact and_iff_left (hS.noClone hε)

/-- **Negative results need only restriction.** If the trace can be restricted to every degree,
a treated point is treatable. Every result of the form "no truth in this world" in `Present`,
`Conditions` and `TruthWorlds` follows from this, not from the full postulate. -/
theorem treatable_of_treats_of_localizes (hL : W.Localizes ε) (hε : W.E ε = ⊤)
    {P : PointLike T} (h : Treats W ε P) : Treatable P :=
  treatable_of_treatsR hL hε ((treats_iff_treatsR_and_noClone hε P).mp h).1

/-- A classical world is inactive for every point that sends `µ` to 0, under restriction alone. -/
theorem classical_not_treats_of_localizes {B : Type*} {W : Appearing Prop B} {ε : B}
    (hL : W.Localizes ε) (hε : W.E ε = ⊤) (P : PointLike Prop) (h0 : ¬ P.φ ⊥) :
    ¬ Treats W ε P := by
  intro h
  obtain ⟨⟨p, hp, hφ⟩, -⟩ := treatable_of_treats_of_localizes hL hε h
  have : p = ⊥ := by
    have hnp : ¬ p := fun hp' => hp (eq_true hp')
    exact eq_false hnp
  exact h0 (this ▸ hφ)

/-! ## The conditions for a truth under existence alone -/

section Conditions

variable {C : BookV.Change T A} {x : BookVI.Point T}

/-- **Condition 5 under existence alone**: organic iff the point is treatable and the trace
has no clone. -/
theorem organic_iff_of_materialist (h : C.IsEvent) (hM : C.after.Materialist) :
    Organic C x ↔ Treatable x.toPointLike ∧ C.after.NoClone (trace C) :=
  ⟨fun ho => (treats_iff_of_materialist hM (trace_max h) _).mp ho.2,
    fun h' => ⟨h, (treats_iff_of_materialist hM (trace_max h) _).mpr h'⟩⟩

/-- **Condition 4 under existence alone**: a clone of the trace makes the world active for every
point, since it is an incorporated element that affirms every point. -/
theorem active_iff_of_materialist (h : C.IsEvent) (hM : C.after.Materialist) :
    Active C x ↔ (∃ p, p ≠ ⊤ ∧ x.φ p) ∨ ¬ C.after.NoClone (trace C) := by
  have hε := trace_max h
  constructor
  · rintro ⟨-, y, hyb, hyne, hφ⟩
    by_cases hE : C.after.E y = ⊤
    · exact Or.inr fun hnc => hyne (hnc y hyb hE)
    · exact Or.inl ⟨C.after.E y, hE, hφ⟩
  · rintro (⟨p, hp, hφ⟩ | hnc)
    · obtain ⟨y, hyE, hyb⟩ := exists_body_elem_of_localizes (hM.localizes (trace C)) hε p
      refine ⟨h, y, hyb, ?_, ?_⟩
      · rintro rfl
        exact hp (hyE ▸ hε)
      · change x.φ (C.after.E y)
        rwa [hyE]
    · obtain ⟨y, hyb, hyE, hyne⟩ := exists_clone_of_not_noClone hnc
      refine ⟨h, y, hyb, hyne, ?_⟩
      change x.φ (C.after.E y)
      rw [hyE]
      exact x.toPointLike.top

/-- **Condition 3 under existence alone**: a clone of the trace counts as a second incorporated
element, in a world whose transcendental is two-valued. -/
theorem consequential_iff_of_materialist [Nontrivial T] (h : C.IsEvent)
    (hM : C.after.Materialist) :
    Consequential C ↔ (∃ p : T, p ≠ ⊥ ∧ p ≠ ⊤) ∨ ¬ C.after.NoClone (trace C) := by
  have hε := trace_max h
  constructor
  · rintro ⟨-, y, hyb, hyne, hy⟩
    by_cases hE : C.after.E y = ⊤
    · exact Or.inr fun hnc => hyne (hnc y hyb hE)
    · exact Or.inl ⟨C.after.E y, hy, hE⟩
  · rintro (⟨p, hp0, hp1⟩ | hnc)
    · obtain ⟨y, hyE, hyb⟩ := exists_body_elem_of_localizes (hM.localizes (trace C)) hε p
      refine ⟨h, y, hyb, ?_, by rw [hyE]; exact hp0⟩
      rintro rfl
      exact hp1 (hyE ▸ hε)
    · obtain ⟨y, hyb, hyE, hyne⟩ := exists_clone_of_not_noClone hnc
      exact ⟨h, y, hyb, hyne, by rw [hyE]; exact top_ne_bot⟩

/-- **The present of an event, under existence alone, is the set of treatable points or
nothing.** -/
theorem present_eq_of_materialist (h : C.IsEvent) (hM : C.after.Materialist) :
    present C = {P | Treatable P ∧ C.after.NoClone (trace C)} :=
  Set.ext fun P => treats_iff_of_materialist hM (trace_max h) P

theorem present_dichotomy (h : C.IsEvent) (hM : C.after.Materialist) :
    present C = {P | Treatable P} ∨ present C = ∅ := by
  rw [present_eq_of_materialist h hM]
  by_cases hnc : C.after.NoClone (trace C)
  · exact Or.inl (Set.ext fun P => ⟨fun h' => h'.1, fun h' => ⟨h', hnc⟩⟩)
  · refine Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun P hP => hnc hP.2)

end Conditions

/-- **Life, under existence alone**: possible iff some point is treatable and the trace has no
clone. -/
theorem life_possible_iff_of_materialist (hM : W.Materialist) (hε : W.E ε = ⊤) :
    (∃ y, Lives W ε y) ↔ (∃ x : BookVI.Point T, Treatable x.toPointLike) ∧ W.NoClone ε := by
  constructor
  · rintro ⟨y, x, hx, -⟩
    obtain ⟨hx', hnc⟩ := (treats_iff_of_materialist hM hε _).mp hx
    exact ⟨⟨x, hx'⟩, hnc⟩
  · rintro ⟨⟨x, hx⟩, hnc⟩
    have ht := (treats_iff_of_materialist hM hε _).mpr ⟨hx, hnc⟩
    obtain ⟨y, hy⟩ := ht.1
    exact ⟨y, x, ht, hy⟩

/-- **Nobody lives in a world whose transcendental has no treatable point**, from restriction
alone. -/
theorem not_lives_of_localizes (hL : W.Localizes ε) (hε : W.E ε = ⊤)
    (h : ¬ ∃ x : BookVI.Point T, Treatable x.toPointLike) : ¬ ∃ y, Lives W ε y := by
  rintro ⟨y, x, hx, -⟩
  exact h ⟨x, treatable_of_treats_of_localizes hL hε hx⟩

/-- In a classical world other than the four-element one nobody lives (`classical_nobody_lives`),
with the strict postulate weakened to restriction at the trace. -/
theorem classical_nobody_lives_of_localizes {B : Type*} [CompleteBooleanAlgebra B]
    {W : Appearing B A} {ε : A} (hL : W.Localizes ε) (hε : W.E ε = ⊤)
    (hnot4 : ¬ ∃ a : B, a ≠ ⊥ ∧ a ≠ ⊤ ∧ ∀ r, r = ⊥ ∨ r = a ∨ r = aᶜ ∨ r = ⊤) :
    ∀ y, ¬ Lives W ε y := fun y hy =>
  not_lives_of_localizes hL hε (fun h => hnot4 (boolean_treatable_iff.mp h)) ⟨y, hy⟩

/-! ## Clones: doubling every element

`thicken W` has two copies `(a, false)` and `(a, true)` of every element `a`, appearing
absolutely identical. It satisfies the existence half whenever `W` does, violates the uniqueness
half, and is isomorphic to `W` in the world. -/

end BookI

namespace Appearing

variable {T : Type*} [Order.Frame T] {A : Type*}

/-- Give every element a twin. -/
def thicken (W : Appearing T A) : Appearing T (A × Bool) where
  Id x y := W.Id x.1 y.1
  symm x y := W.symm x.1 y.1
  trans x y z := W.trans x.1 y.1 z.1

variable (W : Appearing T A)

@[simp] theorem thicken_E (x : A × Bool) : W.thicken.E x = W.E x.1 := rfl

theorem thicken_atomOf (a x : A × Bool) : W.thicken.atomOf a x = W.atomOf a.1 x.1 := rfl

/-- Every element of the double has a twin. -/
theorem thicken_not_separated [Nonempty A] : ¬ W.thicken.Separated := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty A›
  have := h (a, false) (a, true) rfl
  exact Bool.false_ne_true (congrArg Prod.snd this)

/-- **Doubling preserves existence**: if every atom of `W` is real, so is every atom of the
double. -/
theorem thicken_materialist (hM : W.Materialist) : W.thicken.Materialist := by
  intro α hα
  have hcoll : ∀ y b, α (y, b) = α (y, false) := by
    intro y b
    have hle : ∀ c, α (y, c) ≤ W.E y := fun c => by
      have := hα.ax2 (y, c) (y, c)
      rwa [inf_idem] at this
    apply le_antisymm
    · calc α (y, b) = α (y, b) ⊓ W.E y := (inf_eq_left.mpr (hle b)).symm
        _ ≤ α (y, false) := hα.ax1 (y, b) (y, false)
    · calc α (y, false) = α (y, false) ⊓ W.E y := (inf_eq_left.mpr (hle false)).symm
        _ ≤ α (y, b) := hα.ax1 (y, false) (y, b)
  have hat : W.IsAtom fun a => α (a, false) :=
    ⟨fun x y => hα.ax1 (x, false) (y, false), fun x y => hα.ax2 (x, false) (y, false)⟩
  obtain ⟨a, ha⟩ := hM _ hat
  refine ⟨(a, false), funext fun ⟨y, b⟩ => ?_⟩
  rw [hcoll y b, thicken_atomOf]
  exact congrFun ha y

/-- The twin of a maximally existing element is a clone of it. -/
theorem thicken_clone {e : A} (he : W.E e = ⊤) :
    (e, true) ∈ W.thicken.body (e, false) ∧ W.thicken.E (e, true) = ⊤ ∧
      ((e, true) : A × Bool) ≠ (e, false) :=
  ⟨rfl, he, fun h => Bool.false_ne_true (congrArg Prod.snd h).symm⟩

end Appearing

namespace BookI

open Appearing

variable {T : Type*} [Order.Frame T] {A : Type*}

/-- **Nothing is treated in a world with a doubled trace**, whatever the point. -/
theorem not_treats_thicken (W : Appearing T A) {e : A} (he : W.E e = ⊤) (P : PointLike T) :
    ¬ Treats W.thicken (e, false) P := by
  obtain ⟨hb, hE, hne⟩ := W.thicken_clone he
  exact not_treats_of_clone (W := W.thicken) (ε := (e, false)) he hb hE hne P

/-- **The same world, two presentations.** The canonical object over the three-element chain
treats the point "at least 1" (every strict body does), and its double, which is isomorphic to it
in the world (`thickenIso`), treats nothing. -/
theorem doubled_chain :
    Treats (canonical (Fin 3)) ⊤ Chain3.P ∧
      ¬ Treats (canonical (Fin 3)).thicken (⊤, false) Chain3.P :=
  ⟨(canonical_treats_iff Chain3.P).mpr Chain3.treatable,
    not_treats_thicken _ (canonical_E ⊤) _⟩

/-! ## The doubled object is isomorphic to the original in the world -/

section Iso

open CategoryTheory

universe u

variable {T' : Type u} [Order.Frame T']

/-- The inclusion `a ↦ (a, false)` as a relation. -/
def thickenInj (W : Appearing T' A) : Relation W W.thicken where
  toFun a := (a, false)
  map_E _ := rfl
  map_loc a b p h := by
    funext ⟨y, c⟩
    exact congrFun h y

/-- The projection `(a, b) ↦ a` as a relation. -/
def thickenProj (W : Appearing T' A) : Relation W.thicken W where
  toFun x := x.1
  map_E _ := rfl
  map_loc a b p h := by
    funext y
    exact congrFun h (y, false)

/-- A world with every element doubled. -/
def _root_.LogicsOfWorlds.World.thicken (X : World T') : World T' where
  carrier := X.carrier × Bool
  app := X.app.thicken
  materialist := X.app.thicken_materialist X.materialist

/-- **Doubling does not change the object of the world**: an object and its double are
isomorphic in `World T`, which identifies relations that agree up to atoms. -/
def thickenIso (X : World T') : X ≅ X.thicken where
  hom := World.homOfRel (thickenInj X.app)
  inv := World.homOfRel (thickenProj X.app)
  hom_inv_id := Quotient.sound fun _ => rfl
  inv_hom_id := Quotient.sound fun _ => rfl

/-- **Arrows of the world are determined by their effect on atoms.** The world has no arrows
that atoms cannot tell apart: this is how the atomistic half of Veilahti's split holds in
Badiou's format, by construction. -/
theorem _root_.LogicsOfWorlds.World.hom_ext_atoms {X Y : World T'}
    (ρ σ : Relation X.app Y.app)
    (h : ∀ a, Y.app.atomOf (ρ.toFun a) = Y.app.atomOf (σ.toFun a)) :
    World.homOfRel ρ = World.homOfRel σ :=
  Quotient.sound h

end Iso

/-! ## Without existence, the body matters -/

/-- Two elements: the trace `true` (existing maximally) and `false`, of degree `{0, 1}`. -/
def truncated : Appearing (Set (Fin 3)) Bool :=
  relabel fun b => cond b Set.univ {0, 1}

/-- One element: the trace alone. -/
noncomputable def solo : Appearing (Fin 3) Unit := relabel fun _ => ⊤

theorem truncated_E (b : Bool) : truncated.E b = cond b Set.univ {0, 1} := inf_idem _

theorem truncated_le_true : truncated.Le false true := by
  change truncated.E false = truncated.Id false true
  change truncated.E false = _ ⊓ _
  rw [truncated_E]
  simp

/-- **The body treats a point that the transcendental forbids.** In the Boolean world
`𝒫({0,1,2})` no materialist body treats "contains 0" (`Powerset3.not_treats`), but a body that
lacks the other degrees does. -/
theorem treated_not_treatable :
    Treats truncated true Powerset3.P ∧ ¬ Treatable Powerset3.P := by
  have hEf : truncated.E false = {0, 1} := truncated_E false
  have hmem : false ∈ truncated.efficacious true Powerset3.P :=
    ⟨truncated_le_true, by decide, by rw [hEf]; simp [Powerset3.P]⟩
  refine ⟨⟨⟨false, hmem⟩, false, ⟨fun b hb => ?_, fun c hc => hc false hmem⟩, ?_⟩,
    Powerset3.not_treatable⟩
  · have : b = false := by
      cases b
      · rfl
      · exact absurd rfl hb.2.1
    rw [this]
    exact truncated.Le_refl false
  · intro h
    have h0 := congrFun h true
    change truncated.Id false true = truncated.Id true true at h0
    have h2 : (2 : Fin 3) ∈ truncated.Id true true := by simp [truncated, relabel]
    rw [← h0] at h2
    simp [truncated, relabel] at h2

theorem truncated_not_materialist : ¬ truncated.Materialist := fun hM =>
  Powerset3.not_treatable (treatable_of_treats hM (truncated_E true) treated_not_treatable.1)

/-- **The body fails to treat a treatable point.** A trace alone in its world treats nothing, in
a world with a truth. -/
theorem treatable_not_treated : Treatable Chain3.P ∧ ¬ Treats solo () Chain3.P := by
  refine ⟨Chain3.treatable, fun h => ?_⟩
  obtain ⟨⟨x, -, hne, -⟩, -⟩ := h
  exact hne (Subsingleton.elim _ _)

theorem solo_not_materialist : ¬ solo.Materialist := fun hM =>
  treatable_not_treated.2
    (treats_of_treatable hM (inf_idem _) (fun _ _ _ => Subsingleton.elim _ _)
      treatable_not_treated.1)

end BookI

end LogicsOfWorlds
