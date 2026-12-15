import LogicsOfWorlds.BookI.Semantics
import LogicsOfWorlds.BookVI.Points
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-!
# The present as the set of treated points (Book I p. 52, Book VII pp. 488–491)

Book I defines the present by the treatment of points:

> "We will call present, and write `π`, the set of consequences of the
> evental trace, as realized by the successive treatment of points." (p. 52)

and attributes the growth of the present to the growth of the body:

> "the greater the number of escaped slaves, the more the Spartacus-subject
> amplifies and changes in kind, and the more its capacity to treat multiple
> points increases." (p. 52)

Book VII makes "treating a point" precise: the body `C_ε` treats the point
`φ` iff the efficacious part `C_φ = {x ∈ C_ε | x ≠ ε, φ(Ex) = 1}` is
nonempty and its envelope is an organ, i.e. differs from `ε` (pp. 488–490).
`Body.lean` repairs "differs from `ε`" to "prescribes a different atom"
(`TreatsPoint`). Here we add the nonemptiness that Badiou's first case
requires ("Only `ε` affirms the point. The efficacious part `C_φ` is empty;
the point `φ` is not treated by the body", p. 489), which `TreatsPoint`
omits (`treatsPoint_vacuous`).

The main result (`treats_iff`): **under the postulate of materialism, whether
a body treats a point does not depend on the body.** A materialist object in
which the trace exists maximally contains, below the trace, an element of
every degree `p` (`exists_body_elem`). So the efficacious part always
contains elements of every non-maximal degree that affirms the point, and the
organ exists iff those degrees have a non-maximal supremum. Under the strict
postulate (or any materialist object without "clones" of `ε`) this is an
equivalence, and its right-hand side mentions only the transcendental and the
point (`treats_iff_of_strict`, `present_eq`). Consequences:

* the present of an event is the same for every strict post-evental world
  over the same transcendental (`present_indep`): the body's size or
  composition makes no difference, contrary to p. 52;
* in a classical two-valued world no point is ever treated
  (`classical_not_treats`);
* in the Boolean world `𝒫({0,1,2})`, the point "contains 0" is never treated
  (`Powerset3.not_treats`), while in the three-element chain the point
  "at least 1" is always treated (`Chain3.treats`).

So Badiou's conditions 3 and 4 for a truth (p. 490: enough incorporated
elements, some element other than `ε` affirming the point) are automatic
under the postulate, and condition 5 (an organ) is a property of the
transcendental alone.
-/

namespace LogicsOfWorlds

namespace BookI

open Appearing

variable {T : Type*} [Order.Frame T] {A : Type*}

/-- **Treating a point**, with both of Badiou's requirements: the efficacious
part is nonempty and has an envelope that is an organ (prescribes an atom
other than `ε`'s, as repaired in `Body.lean`). -/
def Treats (W : Appearing T A) (ε : A) (P : PointLike T) : Prop :=
  (W.efficacious ε P).Nonempty ∧ W.TreatsPoint ε P

/-! ## `TreatsPoint` alone is too weak -/

/-- In the world after the swap event of Book V (`0` the trace, `1` the new
inexistent), only `ε` affirms the identity point, so by Badiou's case 1
(p. 489) the point is not treated. But `TreatsPoint` holds: the empty
efficacious part has the inexistent `1` as an envelope, and `1` prescribes an
atom other than `ε`'s. -/
theorem treatsPoint_vacuous :
    BookV.Swap.C.after.efficacious 0 BodyCounterexample.idPoint = ∅ ∧
      BookV.Swap.C.after.TreatsPoint 0 BodyCounterexample.idPoint ∧
      ¬ Treats BookV.Swap.C.after 0 BodyCounterexample.idPoint := by
  have hE : ∀ x : Fin 2, BookV.Swap.C.after.E x = (x = 0) := fun x =>
    BookV.Discrete.E_obj (· = (0 : Fin 2)) x
  have hempty : BookV.Swap.C.after.efficacious 0 BodyCounterexample.idPoint = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hne, hφ⟩
    change BookV.Swap.C.after.E x at hφ
    rw [hE] at hφ
    exact hne hφ
  refine ⟨hempty, ⟨1, ⟨fun b hb => by rw [hempty] at hb; exact hb.elim, fun c _ => ?_⟩, ?_⟩,
    fun h => by obtain ⟨x, hx⟩ := h.1; rw [hempty] at hx; exact hx⟩
  · change BookV.Swap.C.after.E 1 = BookV.Swap.C.after.Id 1 c
    rw [hE]
    change ((1 : Fin 2) = 0) = ((1 : Fin 2) = c ∧ (1 : Fin 2) = 0)
    exact propext ⟨fun h => absurd h (by decide), fun h => absurd h.2 (by decide)⟩
  · intro h
    have h0 := congrFun h 0
    change ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0) = ((0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0) at h0
    exact absurd (h0 ▸ ⟨rfl, rfl⟩ : (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0).1 (by decide)

/-! ## A materialist body contains every degree -/

variable {W : Appearing T A} {ε : A}

/-- **Under the postulate, the body contains an element of every degree.**
The localization `ε ⌠ p` is an atom; the postulate makes it real; the element
that prescribes it exists to degree `p` and is incorporated. -/
theorem exists_body_elem (hM : W.Materialist) (hε : W.E ε = ⊤) (p : T) :
    ∃ x, W.E x = p ∧ x ∈ W.body ε := by
  obtain ⟨b, hb⟩ := W.exists_loc_element hM ε p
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

/-- The supremum of the non-maximal degrees that affirm the point. -/
def affSup (P : PointLike T) : T := sSup {p | p ≠ ⊤ ∧ P.φ p}

/-- The condition on `(T, φ)` alone that decides whether a point is treated. -/
def Treatable (P : PointLike T) : Prop := (∃ p, p ≠ ⊤ ∧ P.φ p) ∧ affSup P ≠ ⊤

theorem E_le_of_le {x y : A} (h : W.Le x y) : W.E x ≤ W.E y :=
  h.le.trans (W.Id_le_E_right x y)

/-- **A treated point is treatable**, in any materialist object where the
trace exists maximally. -/
theorem treatable_of_treats (hM : W.Materialist) (hε : W.E ε = ⊤) {P : PointLike T}
    (h : Treats W ε P) : Treatable P := by
  obtain ⟨⟨x, hx⟩, e, he, hatom⟩ := h
  have hEe : ∀ y ∈ W.efficacious ε P, W.E y ≤ W.E e := fun y hy => E_le_of_le (he.1 y hy)
  have hmax : W.E e ≠ ⊤ := fun htop =>
    hatom (W.body_max_atom hε (W.envelope_mem_body P he) htop)
  refine ⟨⟨W.E x, fun htop => hmax (top_le_iff.mp (htop ▸ hEe x hx)), hx.2.2⟩, fun hs => hmax ?_⟩
  apply top_le_iff.mp
  rw [← hs]
  refine sSup_le fun p ⟨hp, hφ⟩ => ?_
  obtain ⟨y, hyE, hyb⟩ := exists_body_elem hM hε p
  have hyne : y ≠ ε := by
    rintro rfl
    exact hp (hyE ▸ hε)
  have hy : y ∈ W.efficacious ε P := ⟨hyb, hyne, by rw [hyE]; exact hφ⟩
  exact hyE ▸ hEe y hy

/-- **A treatable point is treated** by every materialist body without clones
of the trace. -/
theorem treats_of_treatable (hM : W.Materialist) (hε : W.E ε = ⊤)
    (hclone : ∀ x ∈ W.body ε, W.E x = ⊤ → x = ε) {P : PointLike T} (h : Treatable P) :
    Treats W ε P := by
  obtain ⟨⟨p, hp, hφ⟩, hs⟩ := h
  obtain ⟨y, hyE, hyb⟩ := exists_body_elem hM hε p
  have hyne : y ≠ ε := by
    rintro rfl
    exact hp (hyE ▸ hε)
  have hy : y ∈ W.efficacious ε P := ⟨hyb, hyne, by rw [hyE]; exact hφ⟩
  have hle : ∀ b ∈ W.efficacious ε P, W.E b ≤ affSup P := fun b hb =>
    le_sSup ⟨fun htop => hb.2.1 (hclone b hb.1 htop), hb.2.2⟩
  obtain ⟨e, hup, hleast, hEe⟩ :=
    W.P7 hM (B := W.efficacious ε P) fun b hb b' hb' => W.body_compat hb.1 hb'.1
  refine ⟨⟨y, hy⟩, e, ⟨hup, hleast⟩, fun hat => hs ?_⟩
  have h1 : W.Id e ε = ⊤ := by
    have := congrFun hat ε
    change W.Id e ε = W.Id ε ε at this
    rw [this]
    exact hε
  have h2 : W.E e = ⊤ := top_le_iff.mp (h1 ▸ W.Id_le_E_left e ε)
  apply top_le_iff.mp
  rw [← h2, hEe]
  exact iSup₂_le hle

/-- Under the strict postulate there are no clones of the trace. -/
theorem no_clone_of_strict (hS : W.StrictMaterialist) (hε : W.E ε = ⊤) :
    ∀ x ∈ W.body ε, W.E x = ⊤ → x = ε := fun _ hx hEx =>
  W.strict_injective hS (W.body_max_atom hε hx hEx)

/-- **Main theorem.** In a strict materialist post-evental object, the body
treats a point iff the point is treatable, a condition on `T` and `φ` only. -/
theorem treats_iff_of_strict (hS : W.StrictMaterialist) (hε : W.E ε = ⊤) (P : PointLike T) :
    Treats W ε P ↔ Treatable P :=
  ⟨treatable_of_treats hS.materialist hε,
    treats_of_treatable hS.materialist hε (no_clone_of_strict hS hε)⟩

/-! ## The present of an event -/

/-- The present of an event: the points its body treats (p. 52; dictionary,
p. 592: "a present is the set of consequences in a world of an evental
trace. These consequences only unfold to the extent that a body is capable of
holding some points"). -/
def present (C : BookV.Change T A) : Set (PointLike T) := {P | Treats C.after (trace C) P}

theorem present_eq {C : BookV.Change T A} (h : C.IsEvent) (hS : C.after.StrictMaterialist) :
    present C = {P | Treatable P} :=
  Set.ext fun P => treats_iff_of_strict hS (trace_max h) P

/-- **The present does not depend on the body.** Any two events over the same
transcendental whose post-evental worlds obey the strict postulate have the
same present, whatever their sites, traces and bodies. -/
theorem present_indep {A' : Type*} {C : BookV.Change T A} {C' : BookV.Change T A'}
    (h : C.IsEvent) (hS : C.after.StrictMaterialist)
    (h' : C'.IsEvent) (hS' : C'.after.StrictMaterialist) : present C = present C' := by
  rw [present_eq h hS, present_eq h' hS']

/-! ## The canonical object: the transcendental itself

`T` appears in itself with `Id(p, q) = p ∩ q`. This object obeys the strict
postulate, and `M` exists maximally in it, so it can play the world after an
event with trace `M`. It shows that the hypotheses above are satisfiable for
every `T`. -/

/-- `T` as an object of its own world. -/
def canonical (T : Type*) [Order.Frame T] : Appearing T T where
  Id p q := p ⊓ q
  symm := inf_comm
  trans _ _ _ := inf_le_inf inf_le_left inf_le_right

theorem canonical_E (p : T) : (canonical T).E p = p := inf_idem p

theorem canonical_strict : (canonical T).StrictMaterialist := by
  intro α hα
  have hle : ∀ y, α y ≤ y := fun y => by
    have := hα.ax2 y y
    change α y ⊓ α y ≤ y ⊓ y at this
    rwa [inf_idem, inf_idem] at this
  have hα_eq : α = (canonical T).atomOf (⨆ x, α x) := by
    funext y
    change α y = (⨆ x, α x) ⊓ y
    apply le_antisymm (le_inf (le_iSup α y) (hle y))
    rw [iSup_inf_eq]
    refine iSup_le fun x => ?_
    calc α x ⊓ y = α x ⊓ (x ⊓ y) := by rw [← inf_assoc, inf_eq_left.mpr (hle x)]
      _ ≤ α y := hα.ax1 x y
  refine ⟨⨆ x, α x, hα_eq, fun b hb => ?_⟩
  have h1 := congrFun hb ⊤
  have h2 := congrFun hα_eq ⊤
  change α ⊤ = b ⊓ ⊤ at h1
  change α ⊤ = (⨆ x, α x) ⊓ ⊤ at h2
  rw [inf_top_eq] at h1 h2
  exact h1.symm.trans h2

/-- In the canonical object with trace `M`, the treated points are exactly the
treatable ones. -/
theorem canonical_treats_iff (P : PointLike T) : Treats (canonical T) ⊤ P ↔ Treatable P :=
  treats_iff_of_strict canonical_strict (canonical_E ⊤) P

/-! ## Examples -/

/-- **Classical worlds are inactive.** Over the two-valued transcendental, no
materialist body treats any point that sends `µ` to 0 (as Book VI points
do). -/
theorem classical_not_treats {W : Appearing Prop A} {ε : A} (hM : W.Materialist)
    (hε : W.E ε = ⊤) (P : PointLike Prop) (h0 : ¬ P.φ ⊥) : ¬ Treats W ε P := by
  intro h
  obtain ⟨⟨p, hp, hφ⟩, -⟩ := treatable_of_treats hM hε h
  have : p = ⊥ := by
    have hnp : ¬ p := fun hp' => hp (eq_true hp')
    exact eq_false hnp
  exact h0 (this ▸ hφ)

namespace Powerset3

/-- The point "contains `0`" of the Boolean transcendental `𝒫({0,1,2})`. -/
def P : PointLike (Set (Fin 3)) where
  φ p := (0 : Fin 3) ∈ p
  mono _ _ h hp := h hp
  top := Set.mem_univ _

/-- It is a genuine point in the sense of Book VI, "a surjective `∩`-`Σ`
function of `T` on `{0, 1}`" (p. 441): it sends `µ` to 0 and preserves `∩`
and arbitrary `Σ`. -/
theorem isPoint : ¬ P.φ ⊥ ∧ (∀ p q, P.φ (p ⊓ q) ↔ P.φ p ∧ P.φ q) ∧
    ∀ S : Set (Set (Fin 3)), P.φ (sSup S) ↔ ∃ p ∈ S, P.φ p := by
  refine ⟨fun h => h, fun p q => Iff.rfl, fun S => ?_⟩
  change (0 : Fin 3) ∈ ⋃₀ S ↔ _
  simp only [Set.mem_sUnion]
  rfl

theorem not_treatable : ¬ Treatable P := by
  rintro ⟨-, hs⟩
  apply hs
  apply top_le_iff.mp
  have h01 : ({0, 1} : Set (Fin 3)) ∈ {p | p ≠ ⊤ ∧ P.φ p} := by
    refine ⟨fun h => ?_, by simp [P]⟩
    have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ Set.mem_univ _
    simp at this
  have h02 : ({0, 2} : Set (Fin 3)) ∈ {p | p ≠ ⊤ ∧ P.φ p} := by
    refine ⟨fun h => ?_, by simp [P]⟩
    have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ Set.mem_univ _
    simp at this
  calc (⊤ : Set (Fin 3)) = {0, 1} ⊔ {0, 2} := by
        ext x
        fin_cases x <;> simp
    _ ≤ affSup P := sup_le (le_sSup h01) (le_sSup h02)

/-- **In the Boolean world `𝒫({0,1,2})` the point "contains 0" is never
treated**, by any materialist body. Its affirmations `{0,1}` and `{0,2}` are
each non-maximal, but together they cover everything, so every efficacious
part has the trace's own atom as its synthesis: it is "dispersed or
inorganic" (p. 488). -/
theorem not_treats {A : Type*} {W : Appearing (Set (Fin 3)) A} {ε : A} (hM : W.Materialist)
    (hε : W.E ε = ⊤) : ¬ Treats W ε P := fun h => not_treatable (treatable_of_treats hM hε h)

end Powerset3

namespace Chain3

/-- The point "at least `1`" of the three-element chain `0 < 1 < 2`. -/
def P : PointLike (Fin 3) where
  φ p := 1 ≤ p
  mono _ _ h hp := hp.trans h
  top := le_top

theorem top_eq : (⊤ : Fin 3) = 2 := rfl

theorem treatable : Treatable P := by
  have hset : {p : Fin 3 | p ≠ ⊤ ∧ P.φ p} = {1} := by
    ext p
    rw [top_eq]
    fin_cases p <;> simp [P]
  refine ⟨⟨1, by rw [top_eq]; decide, le_rfl⟩, ?_⟩
  rw [affSup, hset, sSup_singleton, top_eq]
  decide

/-- **In the three-element chain, every strict post-evental body treats the
point "at least 1".** -/
theorem treats {A : Type*} {W : Appearing (Fin 3) A} {ε : A} (hS : W.StrictMaterialist)
    (hε : W.E ε = ⊤) : Treats W ε P :=
  (treats_iff_of_strict hS hε P).mpr treatable

end Chain3

/-! ## Book VI points

The Book VI formalization (`BookVI/Points.lean`) defines points as surjective
`∩`-`Σ` maps to `{0, 1}`. Each gives a point in the weaker sense used by
Book VII, so the results above apply to them. -/

/-- A Book VI point, seen through the two properties Book VII uses. -/
def _root_.LogicsOfWorlds.BookVI.Point.toPointLike (x : BookVI.Point T) : PointLike T :=
  ⟨x.φ, fun _ _ h => x.mono h, x.top⟩

/-- No materialist body in a classical two-valued world treats any Book VI
point. -/
theorem classical_not_treats_point {A : Type*} {W : Appearing Prop A} {ε : A}
    (hM : W.Materialist) (hε : W.E ε = ⊤) (x : BookVI.Point Prop) :
    ¬ Treats W ε x.toPointLike :=
  classical_not_treats hM hε _ x.not_bot

/-- In the three-element chain, the Book VI point "is the degree maximal?"
(`BookVI.Chain3.top`) is affirmed only by `M`, so no body ever treats it:
Badiou's case 1, an "inactive" world for that point (p. 490). The point
"at least 1" (`Chain3.P`) is always treated. -/
theorem Chain3.top_not_treatable : ¬ Treatable BookVI.Chain3.top.toPointLike := by
  rintro ⟨⟨p, hp, hφ⟩, -⟩
  exact hp (hφ.trans BookVI.Chain3.two_eq_top)

end BookI

end LogicsOfWorlds
