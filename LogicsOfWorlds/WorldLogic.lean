import LogicsOfWorlds.TruthValues
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# The logic of a world is the logic of its transcendental

Badiou: "the connector 'and' is represented by the conjunction, the
existential quantifier by the envelope (in its complete sense), negation by
the reverse, implication by dependence, and the connector 'or' by the
envelope (of two degrees) or union" (*Logics of Worlds*, p. 175).

In a topos, a predicate on an object `G` is a subobject of `G`, and the
connectives are the operations of the lattice `Sub(G)` of subobjects:
intersection, union, the largest subobject whose meet with `A` lies in `B`
(implication), and the largest subobject disjoint from `A` (negation). This
file shows that for a world these are exactly Badiou's transcendental
operations, computed degree by degree.

* `TruthMap G`: the morphisms `G ⟶ T` into the transcendental sheaf,
  i.e. the natural assignments of a degree `φ(x) ≤ p` to the sections `x` of
  `G` over `p`. Ordered degree by degree, they form a Heyting algebra whose
  operations are conjunction and union, and dependence and reverse taken
  inside the region `p` of the section (`TruthMap.inf_val`, `sup_val`,
  `himp_val`, `compl_val`).
* `subobjectOrderIso G : Subobject G ≃o TruthMap G`: a subobject goes to its
  characteristic map (`chiMap`), and **one subobject lies in another exactly
  when its truth values are everywhere smaller**.
* Hence the connectives (`chiMap_inf`, `chiMap_sup`, `chiMap_subobjectHImp`,
  `chiMap_subobjectCompl`, and degree by degree `connectives_val`): the
  intersection of two subobjects has the conjunction of their truth values,
  their union has the union; the implication `A ⇒ B`, the largest subobject
  whose meet with `A` lies in `B` (`le_subobjectHImp_iff`), has the
  dependence; and the negation of `A`, the largest subobject disjoint from
  `A` (`le_subobjectCompl_iff`), has the reverse. The whole object and the
  least subobject have the maximum and the minimum (`chiMap_top`,
  `chiMap_bot`).

Two consequences:

* `chiMap_val_of_bot`: at an inexistent (a section over `µ`) every
  statement, affirmative or negative, has the value `µ`, which there is both
  the minimum and the maximum;
* `excludedMiddle_iff`: excluded middle `A ∪ ¬A = G` holds for every
  subobject of every object exactly when the transcendental is classical,
  `p ∪ ¬p = M` (p. 178). Badiou's classical worlds are exactly the worlds
  whose topos is Boolean.

The existential quantifier (the image of a subobject along a morphism) is
not treated here.
-/

universe u

open CategoryTheory Opposite Limits

namespace LogicsOfWorlds

variable {T : Type u} [Order.Frame T]

/-- Relative dependence: inside the region `r`, the dependence of `b ∩ r` on
`a ∩ r` is the dependence of `b` on `a`. -/
theorem himp_inf_inf_inf_self (a b r : T) : ((a ⊓ r) ⇨ (b ⊓ r)) ⊓ r = (a ⇨ b) ⊓ r := by
  refine eq_of_forall_le_iff fun t => ?_
  rw [le_inf_iff, le_inf_iff, le_himp_iff, le_himp_iff]
  constructor
  · rintro ⟨h, hr⟩
    have e : t ⊓ (a ⊓ r) = t ⊓ a := by
      rw [← inf_assoc]; exact inf_eq_left.mpr (inf_le_left.trans hr)
    exact ⟨(e ▸ h).trans inf_le_left, hr⟩
  · rintro ⟨h, hr⟩
    exact ⟨le_inf ((inf_le_inf_left t inf_le_left).trans h) (inf_le_left.trans hr), hr⟩

/-! ## Truth maps -/

/-- A **truth map** on a sheaf `G`: a morphism from `G` to the transcendental
sheaf. It assigns to each section `x` of `G` over `p` a degree `φ(x) ≤ p`,
compatibly with restriction. -/
def TruthMap (G : Sheaf (frameTopology T) (Type u)) :=
  G ⟶ (transcendentalSheaf T).toSheaf

namespace TruthMap

variable {G : Sheaf (frameTopology T) (Type u)}

/-- A truth map is a morphism of sheaves. -/
def toHom (φ : TruthMap G) : G ⟶ (transcendentalSheaf T).toSheaf := φ

/-- The degree that a truth map assigns to a section over `p`. -/
def val (φ : TruthMap G) {p : T} (x : G.obj.obj (op p)) : T :=
  (φ.toHom.hom.app (op p) x).val

theorem val_le (φ : TruthMap G) {p : T} (x : G.obj.obj (op p)) : φ.val x ≤ p :=
  (φ.toHom.hom.app (op p) x).property

/-- Truth values are compatible with restriction: restricting a section to
`r` cuts its truth value down to `r`. -/
theorem val_res (φ : TruthMap G) {p r : T} (h : r ≤ p) (x : G.obj.obj (op p)) :
    φ.val (G.obj.map (homOfLE h).op x) = φ.val x ⊓ r := by
  have e := NatTrans.naturality_apply φ.toHom.hom (homOfLE h).op x
  exact congrArg Subtype.val e

@[ext]
theorem ext {φ ψ : TruthMap G} (h : ∀ (p : T) (x : G.obj.obj (op p)), φ.val x = ψ.val x) :
    φ = ψ :=
  Sheaf.hom_ext (NatTrans.ext (funext fun p =>
    ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (h p.unop x)))

/-- A truth map from its values. -/
def mk (f : ∀ p : T, G.obj.obj (op p) → T) (hle : ∀ p x, f p x ≤ p)
    (hres : ∀ (p r : T) (h : r ≤ p) (x : G.obj.obj (op p)),
      f r (G.obj.map (homOfLE h).op x) = f p x ⊓ r) : TruthMap G :=
  ObjectProperty.homMk
    { app := fun p => ↾fun x => ⟨f p.unop x, hle _ x⟩
      naturality := fun p p' g => ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (hres p.unop p'.unop (leOfHom g.unop) x) }

@[simp]
theorem mk_val (f : ∀ p : T, G.obj.obj (op p) → T) (hle) (hres) {p : T}
    (x : G.obj.obj (op p)) : (mk f hle hres).val x = f p x := rfl

/-! ### The Heyting algebra of truth maps -/

instance : LE (TruthMap G) := ⟨fun φ ψ => ∀ (p : T) (x : G.obj.obj (op p)), φ.val x ≤ ψ.val x⟩

instance : LT (TruthMap G) := ⟨fun φ ψ => φ ≤ ψ ∧ ¬ ψ ≤ φ⟩

theorem le_def {φ ψ : TruthMap G} : φ ≤ ψ ↔ ∀ (p : T) (x : G.obj.obj (op p)), φ.val x ≤ ψ.val x :=
  Iff.rfl

/-- Union, degree by degree. -/
instance : Max (TruthMap G) :=
  ⟨fun φ ψ => mk (fun _ x => φ.val x ⊔ ψ.val x) (fun _ x => sup_le (φ.val_le x) (ψ.val_le x))
    (fun _ _ h x => by rw [val_res, val_res, inf_sup_right])⟩

/-- Conjunction, degree by degree. -/
instance : Min (TruthMap G) :=
  ⟨fun φ ψ => mk (fun _ x => φ.val x ⊓ ψ.val x) (fun _ x => inf_le_left.trans (φ.val_le x))
    (fun _ _ h x => by rw [val_res, val_res]; exact (inf_inf_distrib_right _ _ _).symm)⟩

@[simp] theorem sup_val (φ ψ : TruthMap G) {p : T} (x : G.obj.obj (op p)) :
    (φ ⊔ ψ).val x = φ.val x ⊔ ψ.val x := rfl

@[simp] theorem inf_val (φ ψ : TruthMap G) {p : T} (x : G.obj.obj (op p)) :
    (φ ⊓ ψ).val x = φ.val x ⊓ ψ.val x := rfl

/-- The values of all truth maps, as one function. -/
def toFun (φ : TruthMap G) : ∀ p : T, G.obj.obj (op p) → T := fun _ x => φ.val x

theorem toFun_injective : Function.Injective (toFun (G := G)) :=
  fun _ _ h => ext fun p x => congrFun (congrFun h p) x

instance : DistribLattice (TruthMap G) :=
  toFun_injective.distribLattice _ Iff.rfl
    (fun {_ _} => by rw [lt_iff_le_not_ge]; exact Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : BoundedOrder (TruthMap G) where
  top := mk (fun p _ => p) (fun _ _ => le_rfl) (fun _ _ h _ => (inf_eq_right.mpr h).symm)
  le_top φ _ x := φ.val_le x
  bot := mk (fun _ _ => ⊥) (fun _ _ => bot_le) (fun _ _ _ _ => (bot_inf_eq _).symm)
  bot_le _ _ _ := bot_le

@[simp] theorem top_val {p : T} (x : G.obj.obj (op p)) : (⊤ : TruthMap G).val x = p := rfl

@[simp] theorem bot_val {p : T} (x : G.obj.obj (op p)) : (⊥ : TruthMap G).val x = ⊥ := rfl

/-- **Dependence**, degree by degree, inside the region of the section. -/
def himp' (φ ψ : TruthMap G) : TruthMap G :=
  mk (fun p x => (φ.val x ⇨ ψ.val x) ⊓ p) (fun _ _ => inf_le_right) (fun p r h x => by
    rw [val_res, val_res, himp_inf_inf_inf_self, inf_assoc, inf_eq_right.mpr h])

instance : HeytingAlgebra (TruthMap G) :=
  HeytingAlgebra.ofHImp himp' fun χ φ ψ => by
    change (∀ (p : T) (x : G.obj.obj (op p)), χ.val x ≤ (φ.val x ⇨ ψ.val x) ⊓ p) ↔
      ∀ (p : T) (x : G.obj.obj (op p)), χ.val x ⊓ φ.val x ≤ ψ.val x
    refine forall_congr' fun p => forall_congr' fun x => ?_
    rw [le_inf_iff, le_himp_iff, and_iff_left (χ.val_le x)]

@[simp] theorem himp_val (φ ψ : TruthMap G) {p : T} (x : G.obj.obj (op p)) :
    (φ ⇨ ψ).val x = (φ.val x ⇨ ψ.val x) ⊓ p := rfl

/-- **Reverse**, degree by degree, inside the region of the section. -/
@[simp] theorem compl_val (φ : TruthMap G) {p : T} (x : G.obj.obj (op p)) :
    φᶜ.val x = (φ.val x)ᶜ ⊓ p := by
  change (φ.val x ⇨ ⊥) ⊓ p = _
  rw [himp_bot]

/-- The truth map with constant global value `a`: over `p`, the degree
`a ∩ p`. -/
def const (a : T) : TruthMap G :=
  mk (fun p _ => a ⊓ p) (fun _ _ => inf_le_right)
    (fun _ _ h _ => by rw [inf_assoc, inf_eq_right.mpr h])

@[simp] theorem const_val (a : T) {p : T} (x : G.obj.obj (op p)) :
    (const a : TruthMap G).val x = a ⊓ p := rfl

end TruthMap

/-! ## Subobjects are truth maps -/

variable {G : Sheaf (frameTopology T) (Type u)}

/-- The components of a monomorphism of sheaves are injective. -/
theorem injective_app_of_mono {F : Sheaf (frameTopology T) (Type u)} (m : F ⟶ G) [Mono m]
    (p : Tᵒᵖ) : Function.Injective (m.hom.app p) :=
  (mono_iff_injective (m.hom.app p)).mp inferInstance

/-- The truth map of a subobject: its characteristic map, with values in the
transcendental. -/
noncomputable def chiMap (A : Subobject G) : TruthMap G := transcendentalClassifier.χ A.arrow

theorem le_chiMap_iff (A : Subobject G) {p r : T} (h : r ≤ p) (x : G.obj.obj (op p)) :
    r ≤ (chiMap A).val x ↔
      ∃ a : (A : Sheaf (frameTopology T) (Type u)).obj.obj (op r),
        G.obj.map (homOfLE h).op x = A.arrow.hom.app (op r) a :=
  le_χ_iff A.arrow h x

theorem chiMap_mono {A B : Subobject G} (h : A ≤ B) : chiMap A ≤ chiMap B := by
  intro p x
  have hr := (chiMap A).val_le x
  obtain ⟨a, ha⟩ := (le_chiMap_iff A hr x).mp le_rfl
  refine (le_chiMap_iff B hr x).mpr ⟨(Subobject.ofLE A B h).hom.app (op _) a, ha.trans ?_⟩
  exact (congrArg (fun f => f.hom.app (op _) a) (Subobject.ofLE_arrow h)).symm

theorem le_of_chiMap_le {A B : Subobject G} (h : chiMap A ≤ chiMap B) : A ≤ B := by
  have key : ∀ (p : T) (a : (A : Sheaf (frameTopology T) (Type u)).obj.obj (op p)),
      ∃ b : (B : Sheaf (frameTopology T) (Type u)).obj.obj (op p),
        B.arrow.hom.app (op p) b = A.arrow.hom.app (op p) a := by
    intro p a
    have h₁ : (chiMap A).val (A.arrow.hom.app (op p) a) = p :=
      (χ_eq_top_iff A.arrow _).mpr ⟨a, rfl⟩
    have h₂ : (chiMap B).val (A.arrow.hom.app (op p) a) = p :=
      le_antisymm ((chiMap B).val_le _) (h₁.symm.le.trans (h p _))
    obtain ⟨b, hb⟩ := (χ_eq_top_iff B.arrow _).mp h₂
    exact ⟨b, hb.symm⟩
  choose g hg using key
  have inj : ∀ p : T, Function.Injective (B.arrow.hom.app (op p)) :=
    fun p => injective_app_of_mono B.arrow (op p)
  let f : (A : Sheaf (frameTopology T) (Type u)) ⟶ (B : Sheaf (frameTopology T) (Type u)) :=
    ObjectProperty.homMk
      { app := fun p => ↾(g p.unop)
        naturality := fun p p' k => ConcreteCategory.hom_ext _ _ fun a => inj p'.unop
          ((hg p'.unop _).trans ((NatTrans.naturality_apply A.arrow.hom k a).trans
            ((congrArg (G.obj.map k) (hg p.unop a).symm).trans
              (NatTrans.naturality_apply B.arrow.hom k _).symm))) }
  exact Subobject.le_of_comm f (Sheaf.hom_ext (NatTrans.ext (funext fun p =>
    ConcreteCategory.hom_ext _ _ fun a => hg p.unop a)))

/-- **The subobjects of an object are ordered exactly like their truth
maps**: one subobject lies in another iff its truth values are everywhere
smaller. -/
noncomputable def subobjectOrderIso (G : Sheaf (frameTopology T) (Type u)) :
    Subobject G ≃o TruthMap G where
  toEquiv := (transcendentalClassifier (T := T)).representableBy.homEquiv.symm
  map_rel_iff' := ⟨le_of_chiMap_le, chiMap_mono⟩

theorem subobjectOrderIso_apply (A : Subobject G) : subobjectOrderIso G A = chiMap A := rfl

/-! ## The connectives -/

/-- **"And" is conjunction** (p. 176): the truth map of the meet of two
subobjects (their intersection) is the conjunction of their truth maps. -/
theorem chiMap_inf (A B : Subobject G) : chiMap (A ⊓ B) = chiMap A ⊓ chiMap B :=
  (subobjectOrderIso G).map_inf A B

/-- **"Or" is union** (p. 175): the truth map of the join of two subobjects
(their union) is the union of their truth maps. -/
theorem chiMap_sup (A B : Subobject G) : chiMap (A ⊔ B) = chiMap A ⊔ chiMap B :=
  (subobjectOrderIso G).map_sup A B

/-- The whole object has, at each section, the maximum of its region as
truth value... -/
theorem chiMap_top : chiMap (⊤ : Subobject G) = ⊤ := (subobjectOrderIso G).map_top

/-- ... and the least subobject has the minimum `µ` everywhere. -/
theorem chiMap_bot : chiMap (⊥ : Subobject G) = ⊥ := (subobjectOrderIso G).map_bot

/-- The implication of two subobjects, read off the truth maps. -/
noncomputable def subobjectHImp (A B : Subobject G) : Subobject G :=
  (subobjectOrderIso G).symm (chiMap A ⇨ chiMap B)

/-- **"Implies" is dependence** (p. 175): `A ⇒ B` is the largest subobject
whose meet with `A` lies in `B`... -/
theorem le_subobjectHImp_iff {A B C : Subobject G} :
    C ≤ subobjectHImp A B ↔ C ⊓ A ≤ B := by
  rw [subobjectHImp, OrderIso.le_symm_apply, le_himp_iff, ← subobjectOrderIso_apply,
    ← subobjectOrderIso_apply, ← OrderIso.map_inf, OrderIso.le_iff_le]

/-- ... and at a section over `p` its truth value is the dependence of the
truth value in `B` on the truth value in `A`, inside `p`. -/
theorem chiMap_subobjectHImp (A B : Subobject G) :
    chiMap (subobjectHImp A B) = chiMap A ⇨ chiMap B :=
  (subobjectOrderIso G).apply_symm_apply _

/-- The negation of a subobject, read off the truth maps. -/
noncomputable def subobjectCompl (A : Subobject G) : Subobject G :=
  (subobjectOrderIso G).symm (chiMap A)ᶜ

/-- **"Not" is the reverse** (p. 175): the negation of `A` is the largest
subobject disjoint from `A`... -/
theorem le_subobjectCompl_iff {A C : Subobject G} :
    C ≤ subobjectCompl A ↔ C ⊓ A = ⊥ := by
  rw [subobjectCompl, OrderIso.le_symm_apply, le_compl_iff_disjoint_right, disjoint_iff,
    ← subobjectOrderIso_apply, ← OrderIso.map_inf, ← (subobjectOrderIso G).map_bot,
    (subobjectOrderIso G).apply_eq_iff_eq]

/-- ... and at a section over `p` its truth value is the reverse of the truth
value in `A`, inside `p`. -/
theorem chiMap_subobjectCompl (A : Subobject G) : chiMap (subobjectCompl A) = (chiMap A)ᶜ :=
  (subobjectOrderIso G).apply_symm_apply _

/-- **The connectives, degree by degree.** At a section `x` over `p`, the
truth values of `A ∩ B`, `A ∪ B`, `A ⇒ B` and `¬A` are the conjunction, the
union, the dependence and the reverse of the truth values of `A` and `B`,
the last two taken inside the region `p`. -/
theorem connectives_val (A B : Subobject G) {p : T} (x : G.obj.obj (op p)) :
    (chiMap (A ⊓ B)).val x = (chiMap A).val x ⊓ (chiMap B).val x ∧
    (chiMap (A ⊔ B)).val x = (chiMap A).val x ⊔ (chiMap B).val x ∧
    (chiMap (subobjectHImp A B)).val x = ((chiMap A).val x ⇨ (chiMap B).val x) ⊓ p ∧
    (chiMap (subobjectCompl A)).val x = ((chiMap A).val x)ᶜ ⊓ p := by
  rw [chiMap_inf, chiMap_sup, chiMap_subobjectHImp, chiMap_subobjectCompl, TruthMap.compl_val]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Inexistents and classical worlds -/

/-- **At an inexistent, truth and falsity coincide.** A section over the
minimum `µ` (an element that inexists) gets the value `µ` from every
subobject: every statement about it, affirmative or negative, has the value
`µ`, which in its region is both the minimum and the maximum. -/
theorem chiMap_val_of_bot (A : Subobject G) (x : G.obj.obj (op ⊥)) : (chiMap A).val x = ⊥ :=
  le_bot_iff.mp ((chiMap A).val_le x)

/-- In a classical world, "`P(x)` or not `P(x)`" is as true as `x` exists. -/
theorem excludedMiddle_val (hT : ∀ a : T, a ⊔ aᶜ = ⊤) (A : Subobject G) {p : T}
    (x : G.obj.obj (op p)) : (chiMap (A ⊔ subobjectCompl A)).val x = p := by
  rw [chiMap_sup, chiMap_subobjectCompl, TruthMap.sup_val, TruthMap.compl_val, sup_inf_left,
    hT, top_inf_eq, sup_eq_right.mpr ((chiMap A).val_le x)]

/-- **Classical worlds are exactly the Boolean toposes** (p. 178:
"the equation `p ∪ ¬p = M` is not a transcendental law"). Every subobject of
every object of the world satisfies excluded middle, `A ∪ ¬A = G`, exactly
when the transcendental is classical. -/
theorem excludedMiddle_iff :
    (∀ (G : Sheaf (frameTopology T) (Type u)) (A : Subobject G), A ⊔ subobjectCompl A = ⊤) ↔
      ∀ a : T, a ⊔ aᶜ = ⊤ := by
  constructor
  · intro h a
    let G := Sheaf.terminal (frameTopology T) Types.isTerminalPUnit
    let A : Subobject G := (subobjectOrderIso G).symm (TruthMap.const a)
    have hA : chiMap A = TruthMap.const a := (subobjectOrderIso G).apply_symm_apply _
    have e := congrArg (fun A : Subobject G => (chiMap A).val (p := ⊤) PUnit.unit) (h G A)
    simp only [chiMap_sup, chiMap_subobjectCompl, chiMap_top, hA] at e
    change a ⊓ ⊤ ⊔ (a ⊓ ⊤ ⇨ ⊥) ⊓ ⊤ = ⊤ at e
    rwa [inf_top_eq, inf_top_eq, himp_bot] at e
  · intro hT G A
    apply (subobjectOrderIso G).injective
    rw [OrderIso.map_top]
    ext p x
    exact excludedMiddle_val hT A x

end LogicsOfWorlds
