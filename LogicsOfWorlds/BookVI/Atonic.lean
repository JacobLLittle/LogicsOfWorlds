import LogicsOfWorlds.BookVI.Points
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Book VI: an explicit atonic classical world

"An atonic world is a world without any points" (p. 444). Badiou proves that
a classical transcendental without isolates is atonic (`atonic_of_no_isolate`)
and says that "the existence of atonic worlds is both formally demonstrable
and empirically corroborated" (p. 420). But he never exhibits a classical
transcendental without isolates. Finite Boolean algebras and power sets all
have isolates, so the example must be infinite and of a different kind.

This file builds one. It is the classical transcendental of "regular" degrees
of the binary tree of finite yes/no histories: the forcing algebra of
set-theoretic independence proofs (Cohen forcing), which Badiou uses in
*Being and Event*.

1. In any transcendental `L`, the **regular degrees**, those with
   `¬¬p = p`, form a classical transcendental (`regularCBA`), with envelope
   `¬¬Σ`.
2. If every nonzero degree of `L` contains two disjoint nonzero degrees, the
   classical transcendental of regular degrees has no isolates
   (`regular_no_isolate`), hence no points (`regular_atonic`).
3. The lower sets of the tree of finite binary sequences (a sequence lies
   below its extensions' prefixes) satisfy that hypothesis: every history can
   be continued in two incompatible ways (`Tree.split`).

So `Tree.World`, the regular degrees on the tree, is a nontrivial classical
transcendental with no points at all (`Tree.atonic`, `Tree.nontrivial`).

Two further facts:

* In a classical world, atonic is *equivalent* to "no isolate"
  (`atonic_iff_no_isolate`); and a classical world with an isolate is
  "neither atonic nor tensed" (p. 423; `neither_atonic_nor_tensed`).
* The tree's own (intuitionistic) transcendental of lower sets has a point
  for every history (`Tree.historyPoint`, injective), infinitely many. Only
  its classical shadow is atonic: **classicization destroys every point**
  (`Tree.classicization_kills_points`).
-/

namespace LogicsOfWorlds

namespace BookVI

open Heyting

variable {L : Type*} [Order.Frame L]

/-! ## Regular degrees form a classical transcendental -/

/-- The regular degrees of a transcendental form a complete Boolean algebra:
a classical transcendental. -/
instance regularCBA : CompleteBooleanAlgebra (Regular L) :=
  { (inferInstance : BooleanAlgebra (Regular L)) with
    sSup := fun S => Regular.toRegular (sSup ((↑) '' S))
    sInf := fun S => Regular.toRegular (sInf ((↑) '' S))
    isLUB_sSup := fun S => ⟨fun a ha => by
        rw [← Regular.coe_le_coe, Regular.coe_toRegular]
        exact (le_sSup (Set.mem_image_of_mem _ ha)).trans le_compl_compl,
      fun b hb => by
        rw [← Regular.coe_le_coe, Regular.coe_toRegular, ← (Regular.prop b).eq]
        exact compl_le_compl (compl_le_compl (sSup_le fun x hx => by
          obtain ⟨a, ha, rfl⟩ := hx
          exact Regular.coe_le_coe.mpr (hb ha)))⟩
    isGLB_sInf := fun S => ⟨fun a ha => by
        rw [← Regular.coe_le_coe, Regular.coe_toRegular, ← (Regular.prop a).eq]
        exact compl_le_compl (compl_le_compl (sInf_le (Set.mem_image_of_mem _ ha))),
      fun b hb => by
        rw [← Regular.coe_le_coe, Regular.coe_toRegular]
        exact (le_sInf fun x hx => by
          obtain ⟨a, ha, rfl⟩ := hx
          exact Regular.coe_le_coe.mpr (hb ha)).trans
          le_compl_compl⟩ }

/-- If every nonzero degree splits into two disjoint nonzero degrees, the
classical transcendental of regular degrees has no isolates. -/
theorem regular_no_isolate
    (hsplit : ∀ a : L, a ≠ ⊥ → ∃ c d, c ≠ ⊥ ∧ d ≠ ⊥ ∧ c ≤ a ∧ d ≤ a ∧ c ⊓ d = ⊥)
    (a : Regular L) : ¬ IsIsolate a := by
  intro ha
  have ha0 : (a : L) ≠ ⊥ := fun h => ha.1 (Regular.coe_injective (h.trans Regular.coe_bot.symm))
  obtain ⟨c, d, hc, hd, hca, hda, hcd⟩ := hsplit a ha0
  -- `b = ¬¬c` is a regular degree strictly between `µ` and `a`.
  set b : Regular L := Regular.toRegular c
  have hb : (b : L) = cᶜᶜ := Regular.coe_toRegular c
  have hba : b ≤ a := by
    rw [← Regular.coe_le_coe, hb, ← (Regular.prop a).eq]
    exact compl_le_compl (compl_le_compl hca)
  have hb0 : b ≠ ⊥ := fun h => hc (le_bot_iff.mp (by
    have : (b : L) = ⊥ := by rw [h]; rfl
    rw [← this, hb]; exact le_compl_compl))
  have hdb : d ⊓ (b : L) = ⊥ := by
    rw [hb]
    have hdc : d ≤ cᶜ := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (by rw [inf_comm]; exact hcd))
    exact le_bot_iff.mp ((inf_le_inf_right _ hdc).trans (by rw [inf_compl_eq_bot]))
  rcases ha.le_iff.mp hba with h | h
  · exact hb0 h
  · apply hd
    rw [← inf_eq_left.mpr hda, ← hdb, h]

/-- **Atonic classical worlds exist** (abstract form): under the splitting
hypothesis the classical transcendental of regular degrees has no points. -/
theorem regular_atonic
    (hsplit : ∀ a : L, a ≠ ⊥ → ∃ c d, c ≠ ⊥ ∧ d ≠ ⊥ ∧ c ≤ a ∧ d ≤ a ∧ c ⊓ d = ⊥) :
    IsEmpty (Point (Regular L)) :=
  atonic_of_no_isolate (regular_no_isolate hsplit)

/-- In a classical world, being atonic is *equivalent* to having no isolate:
Badiou proves one direction (p. 444–446), and every isolate gives a point
(`ofIsolate`). -/
theorem atonic_iff_no_isolate {B : Type*} [CompleteBooleanAlgebra B] :
    IsEmpty (Point B) ↔ ∀ i : B, ¬ IsIsolate i :=
  ⟨fun h _ hi => h.false (ofIsolate hi), atonic_of_no_isolate⟩

/-- "Many worlds are neither atonic nor tensed" (p. 423). In fact every
classical world with an isolate is such a world, e.g. `P({0,1})`. -/
theorem neither_atonic_nor_tensed :
    Nonempty (Point (Set Bool)) ∧ ¬ IsTensed (Set Bool) :=
  ⟨⟨ofIsolate (Set.isAtom_singleton true)⟩, powerset_not_tensed Bool⟩

/-! ## The binary tree -/

/-- Finite yes/no histories. A history lies *below* another if it extends
it: `x ≤ y` iff `y` is a prefix of `x`. -/
def Tree : Type := List Bool

namespace Tree

instance : PartialOrder Tree where
  le x y := List.IsPrefix (α := Bool) y x
  le_refl x := List.prefix_refl (α := Bool) x
  le_trans _ _ _ h₁ h₂ := List.IsPrefix.trans h₂ h₁
  le_antisymm x y h₁ h₂ := (List.IsPrefix.eq_of_length h₂
    (le_antisymm h₂.length_le h₁.length_le))

/-- The degrees: sets of histories closed under extension. -/
abbrev Degrees : Type := LowerSet Tree

/-- The histories extending `x`. -/
def ext (x : Tree) : Degrees := ⟨{z | z ≤ x}, fun _ _ hab hb => hab.trans hb⟩

theorem mem_ext (x z : Tree) : z ∈ ext x ↔ z ≤ x := Iff.rfl

theorem ext_ne_bot (x : Tree) : ext x ≠ ⊥ := fun h => by
  have : x ∈ (ext x : Set Tree) := le_refl x
  rw [h, LowerSet.coe_bot] at this
  exact this

/-- Continue a history by one more answer. -/
def cons (x : Tree) (b : Bool) : Tree := List.append (α := Bool) x [b]

theorem cons_le (x : Tree) (b : Bool) : cons x b ≤ x :=
  List.prefix_append (α := Bool) x [b]

/-- The two continuations of a history are incompatible: no history extends
both. -/
theorem ext_cons_disjoint (x : Tree) : ext (cons x false) ⊓ ext (cons x true) = ⊥ := by
  apply SetLike.coe_injective
  rw [LowerSet.coe_inf, LowerSet.coe_bot]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h₀ h₁
  -- both `x ++ [false]` and `x ++ [true]` are prefixes of `z`, of equal length
  have key : ∀ x z : List Bool, x ++ [false] <+: z → x ++ [true] <+: z → False := by
    intro x z h₀ h₁
    have hpre := List.prefix_of_prefix_length_le h₀ h₁ (by simp)
    have := hpre.eq_of_length (by simp)
    simp at this
  exact key x z h₀ h₁

/-- **Every history splits**: every nonzero degree contains two disjoint
nonzero degrees. -/
theorem split (a : Degrees) (ha : a ≠ ⊥) :
    ∃ c d, c ≠ ⊥ ∧ d ≠ ⊥ ∧ c ≤ a ∧ d ≤ a ∧ c ⊓ d = ⊥ := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ a := by
    by_contra h
    push Not at h
    exact ha (SetLike.coe_injective (by rw [LowerSet.coe_bot]; ext z; simpa using h z))
  refine ⟨ext (cons x false), ext (cons x true), ext_ne_bot _, ext_ne_bot _, ?_, ?_,
    ext_cons_disjoint x⟩
  · intro z hz
    exact a.lower (hz.trans (cons_le x false)) hx
  · intro z hz
    exact a.lower (hz.trans (cons_le x true)) hx

/-- Before classicization the tree is full of points: every history `x`
gives the point "does `x` appear in this degree?". -/
def historyPoint (x : Tree) : Point Degrees where
  φ a := x ∈ a
  map_inf _ _ := LowerSet.mem_inf_iff
  map_sSup _ := LowerSet.mem_sSup_iff
  surj := ⟨⟨⊤, LowerSet.mem_top⟩, ⟨⊥, LowerSet.notMem_bot⟩⟩

/-- Distinct histories give distinct points. -/
theorem historyPoint_injective : Function.Injective historyPoint := fun x y h => by
  have hx : x ∈ ext y := by
    show (historyPoint x).φ (ext y)
    rw [h]; exact le_refl y
  have hy : y ∈ ext x := by
    show (historyPoint y).φ (ext x)
    rw [← h]; exact le_refl x
  exact le_antisymm hx hy

/-- **The atonic world**: the regular degrees of the tree, a classical
transcendental. -/
abbrev World : Type := Regular Degrees

/-- It is a genuine world: `M ≠ µ`. -/
theorem nontrivial : (⊤ : World) ≠ ⊥ := fun h => by
  have h' : ((⊤ : World) : Degrees) = ((⊥ : World) : Degrees) := by rw [h]
  rw [Regular.coe_top, Regular.coe_bot] at h'
  exact ext_ne_bot [] (le_bot_iff.mp (h' ▸ le_top))

/-- It has no isolates. -/
theorem no_isolate (a : World) : ¬ IsIsolate a := regular_no_isolate split a

/-- **It has no points: an explicit atonic classical world.** -/
theorem atonic : IsEmpty (Point World) := regular_atonic split

/-- **Classicization destroys every point.** The intuitionistic tree world
has a point for every history, but its classical shadow (the regular
degrees) has none. -/
theorem classicization_kills_points :
    Infinite (Point Degrees) ∧ IsEmpty (Point World) := by
  refine ⟨?_, atonic⟩
  have : Infinite Tree := inferInstanceAs (Infinite (List Bool))
  exact Infinite.of_injective _ historyPoint_injective

end Tree

end BookVI

end LogicsOfWorlds
