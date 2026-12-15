import LogicsOfWorlds.WorldSorts
import LogicsOfWorlds.WorldEquality

/-!
# Relations between objects are the functional relations of the world's logic

Badiou defines a relation between two objects of a world as a function
between their underlying sets that conserves existence and localization
(*Logics of Worlds*, p. 337):

> A 'relation' from an object (A, α) to an object (B, β) is a function ρ of
> set A towards set B which satisfies, for every a ∈ A: Eρ(a) = Ea,
> ρ(a ⌠ p) = ρ(a) ⌠ p.

The function is a set-theoretic one ("it is simplest to use the old concept of
function", p. 337). With the many-sorted logic of `WorldSorts.lean`, a world
can also speak of a relation between two objects in its own logic: a
two-place predicate `R(x, y)`, with `x` ranging over `A` and `y` over `B`,
whose degrees are measured in the transcendental. This file shows that the
two notions agree.

* `tupleVal_inf_IdTuple`: every predicate on a product of objects respects
  the identities of all of them (no postulate).
* `predicateEquiv`, `subobjectPredicateEquiv`: under the postulate, the
  subobjects of `Π_i A_i` are exactly the degree assignments on tuples of
  elements that are bounded by existence and respect identity (for one
  object, `Appearing.propertyEquiv`).
* `graphSubobject ρ`: the graph of a relation, the subobject of `A × B` in
  which `(a, b)` lies to the degree `β(ρ(a), b)` (`graphSubobject_eltTuple`;
  this uses P.8 and so the postulate on `A`).
* `eqSubobject'`: equality on `B`, the diagonal of `B × B`; the degree of
  `b = b'` is `β(b, b')` (`relVal_diag`, no postulate).
* `eval_functionality`: the degree to which a two-place predicate is
  functional, `(∀x : A)(∀y : B)(∀y' : B) (R(x, y) ∧ R(x, y') ⇒ y = y')`, is
  `Π_{a, b, b'} (R(a, b) ∩ R(a, b') ⇒ β(b, b'))`.
* `graph_total`, `graph_functional`: the graph of every relation is total and
  functional, both with the maximal degree.
* `exists_relation_of_functional`: conversely, when `B` obeys the postulate
  of materialism, every predicate that the world's logic counts as total and
  functional is the graph of a relation in Badiou's sense. No postulate is
  needed on `A`.
* `functional_iff_graph`, `graphSubobject_eq_iff`: under the postulate on both
  objects, relations up to atoms (`Relation.Equiv`, `Repair.lean`) are in one
  to one correspondence with the total and functional subobjects of `A × B`.
* `functional_iff_graph_sem`: the same in the topos: when every object obeys
  the postulate, `X ⊆ A × B` is the graph of a relation iff the topos
  validates "`X` is total" and "`X` is functional" (`sem_eq_top_iff`).
* `materialism_needed`: without the postulate on `B` the converse fails.
* `literal_totality`: with Badiou's literal clause for `∀` (p. 181), "every
  `x` has an image" would get the value `µ` for every predicate, because of
  the inexistent element of `A`.
-/

universe u

open CategoryTheory Opposite Limits

namespace LogicsOfWorlds

variable {T : Type u} [Order.Frame T]

namespace Sorted

variable {S : Type} {A : S → Type u} (W : ∀ s, Appearing T (A s))

/-! ## Predicates on a product respect identity -/

/-- The degree of identity of two tuples of elements of several objects. -/
def IdTuple {n : ℕ} {Γ : Fin n → S} (w w' : ∀ i, A (Γ i)) : T :=
  ⨅ i, (W (Γ i)).Id (w i) (w' i)

theorem IdTuple_le_left {n : ℕ} {Γ : Fin n → S} (w w' : ∀ i, A (Γ i)) :
    IdTuple W w w' ≤ Etuple W w :=
  le_iInf fun i => (iInf_le _ i).trans ((W (Γ i)).Id_le_E_left _ _)

theorem IdTuple_le_right {n : ℕ} {Γ : Fin n → S} (w w' : ∀ i, A (Γ i)) :
    IdTuple W w w' ≤ Etuple W w' :=
  le_iInf fun i => (iInf_le _ i).trans ((W (Γ i)).Id_le_E_right _ _)

theorem IdTuple_comm {n : ℕ} {Γ : Fin n → S} (w w' : ∀ i, A (Γ i)) :
    IdTuple W w w' = IdTuple W w' w :=
  iInf_congr fun i => (W (Γ i)).symm _ _

/-- **Truth maps on a product respect the identity of tuples**: a truth map
on `Π_i A_i` takes the same value at two tuples of elements, as far as they
are identical. No postulate is needed. -/
theorem tupleVal_inf_IdTuple {n : ℕ} {Γ : Fin n → S}
    (ψ : TruthMap (ctxSheaf (atomSheaves W) Γ)) (w w' : ∀ i, A (Γ i)) :
    ψ.val (tup (eltTuple W w)) ⊓ IdTuple W w w' =
      ψ.val (tup (eltTuple W w')) ⊓ IdTuple W w w' := by
  rw [← ψ.val_res (IdTuple_le_left W w w'), ← ψ.val_res (IdTuple_le_right W w w'),
    ctxSheaf_map_tup, ctxSheaf_map_tup]
  refine tupleVal_congr W ψ rfl _ _ fun i => funext fun x => ?_
  change (W (Γ i)).Id (w i) x ⊓ Etuple W w ⊓ IdTuple W w w' =
    (W (Γ i)).Id (w' i) x ⊓ Etuple W w' ⊓ IdTuple W w w'
  rw [inf_assoc, inf_assoc, inf_eq_right.mpr (IdTuple_le_left W w w'),
    inf_eq_right.mpr (IdTuple_le_right W w w')]
  have hq : IdTuple W w w' ≤ (W (Γ i)).Id (w i) (w' i) := iInf_le _ i
  apply le_antisymm
  · refine le_inf ?_ inf_le_right
    calc (W (Γ i)).Id (w i) x ⊓ IdTuple W w w'
        ≤ (W (Γ i)).Id (w' i) (w i) ⊓ (W (Γ i)).Id (w i) x :=
          le_inf (inf_le_right.trans (hq.trans ((W (Γ i)).symm _ _).le)) inf_le_left
      _ ≤ (W (Γ i)).Id (w' i) x := (W (Γ i)).trans _ _ _
  · refine le_inf ?_ inf_le_right
    calc (W (Γ i)).Id (w' i) x ⊓ IdTuple W w w'
        ≤ (W (Γ i)).Id (w i) (w' i) ⊓ (W (Γ i)).Id (w' i) x :=
          le_inf (inf_le_right.trans hq) inf_le_left
      _ ≤ (W (Γ i)).Id (w i) x := (W (Γ i)).trans _ _ _

/-! ## Degrees on tuples are subobjects of the product -/

theorem iInf_inf_inf_self {ι : Sort*} (f : ι → T) (r : T) :
    (⨅ i, f i ⊓ r) ⊓ r = (⨅ i, f i) ⊓ r := by
  apply le_antisymm
  · exact le_inf (le_iInf fun i => inf_le_left.trans ((iInf_le _ i).trans inf_le_left))
      inf_le_right
  · exact le_inf (le_iInf fun i => le_inf (inf_le_left.trans (iInf_le _ i)) inf_le_right)
      inf_le_right

/-- The truth map of a degree assignment `P` on tuples of elements: at a tuple
of atoms `α` over `p`, the value `Σ_w (Π_i α_i(w_i) ∩ P(w)) ∩ p`. -/
def ofDegree {n : ℕ} {Γ : Fin n → S} (P : (∀ i, A (Γ i)) → T) :
    TruthMap (ctxSheaf (atomSheaves W) Γ) :=
  TruthMap.mk (fun p x => (⨆ w, (⨅ i, (untup x i).val (w i)) ⊓ P w) ⊓ p)
    (fun _ _ => inf_le_right)
    (fun p r h x => by
      change (⨆ w, (⨅ i, (untup x i).val (w i) ⊓ r) ⊓ P w) ⊓ r =
        (⨆ w, (⨅ i, (untup x i).val (w i)) ⊓ P w) ⊓ p ⊓ r
      rw [inf_assoc, inf_eq_right.mpr h, iSup_inf_eq, iSup_inf_eq]
      refine iSup_congr fun w => ?_
      calc (⨅ i, (untup x i).val (w i) ⊓ r) ⊓ P w ⊓ r
          = ((⨅ i, (untup x i).val (w i) ⊓ r) ⊓ r) ⊓ P w := inf_right_comm _ _ _
        _ = ((⨅ i, (untup x i).val (w i)) ⊓ r) ⊓ P w := by rw [iInf_inf_inf_self]
        _ = (⨅ i, (untup x i).val (w i)) ⊓ P w ⊓ r := inf_right_comm _ _ _)

/-- At the tuple of atoms of a tuple of elements, the truth map of a degree
assignment that is bounded by existence and respects identity takes the
assigned degree. -/
theorem ofDegree_eltTuple {n : ℕ} {Γ : Fin n → S} {P : (∀ i, A (Γ i)) → T}
    (hE : ∀ w, P w ≤ Etuple W w) (hId : ∀ w w', P w ⊓ IdTuple W w w' ≤ P w')
    (w₀ : ∀ i, A (Γ i)) : (ofDegree W P).val (tup (eltTuple W w₀)) = P w₀ := by
  change (⨆ w, (⨅ i, (W (Γ i)).Id (w₀ i) (w i) ⊓ Etuple W w₀) ⊓ P w) ⊓ Etuple W w₀ = P w₀
  apply le_antisymm
  · refine inf_le_left.trans (iSup_le fun w => ?_)
    calc (⨅ i, (W (Γ i)).Id (w₀ i) (w i) ⊓ Etuple W w₀) ⊓ P w ≤ P w ⊓ IdTuple W w w₀ :=
          le_inf inf_le_right (le_iInf fun i => inf_le_left.trans ((iInf_le _ i).trans
            (inf_le_left.trans ((W (Γ i)).symm _ _).le)))
      _ ≤ P w₀ := hId w w₀
  · refine le_inf (le_iSup_of_le w₀ (le_inf (le_iInf fun i => le_inf ?_ (hE w₀)) le_rfl))
      (hE w₀)
    exact (hE w₀).trans (Etuple_le W w₀ i)

/-- The subobject of a product that a degree assignment defines. -/
noncomputable def degreeSubobject {n : ℕ} {Γ : Fin n → S} (P : (∀ i, A (Γ i)) → T) :
    Subobject (ctxSheaf (atomSheaves W) Γ) :=
  (subobjectOrderIso _).symm (ofDegree W P)

theorem chiMap_degreeSubobject {n : ℕ} {Γ : Fin n → S} (P : (∀ i, A (Γ i)) → T) :
    chiMap (degreeSubobject W P) = ofDegree W P := by
  rw [degreeSubobject, ← subobjectOrderIso_apply, OrderIso.apply_symm_apply]

theorem degreeSubobject_eltTuple {n : ℕ} {Γ : Fin n → S} {P : (∀ i, A (Γ i)) → T}
    (hE : ∀ w, P w ≤ Etuple W w) (hId : ∀ w w', P w ⊓ IdTuple W w w' ≤ P w')
    (w₀ : ∀ i, A (Γ i)) : (chiMap (degreeSubobject W P)).val (tup (eltTuple W w₀)) = P w₀ := by
  rw [chiMap_degreeSubobject, ofDegree_eltTuple W hE hId]

/-- Under the postulate, every section of a product is the restriction of the
section of a tuple of elements. -/
theorem exists_eltTuple_res {n : ℕ} {Γ : Fin n → S} (hM : ∀ i, (W (Γ i)).Materialist)
    {p : T} (x : (ctxSheaf (atomSheaves W) Γ).obj.obj (op p)) :
    ∃ (w : ∀ i, A (Γ i)) (h : p ≤ Etuple W w),
      x = (ctxSheaf (atomSheaves W) Γ).obj.map (homOfLE h).op (tup (eltTuple W w)) := by
  have key : ∀ i, ∃ a : A (Γ i), p = (W (Γ i)).E a ∧ (untup x i).val = (W (Γ i)).atomOf a :=
    fun i => (W (Γ i)).exists_eltSection (hM i) (untup x i)
  choose w hw using key
  have h : p ≤ Etuple W w := le_iInf fun i => (hw i).1.le
  refine ⟨w, h, ?_⟩
  change untup x = resTuple h (eltTuple W w)
  funext i
  apply Subtype.ext
  change (untup x i).val =
    Appearing.res (Appearing.res ((W (Γ i)).atomOf (w i)) (Etuple W w)) p
  rw [Appearing.res_res, inf_eq_right.mpr h, (hw i).2, (hw i).1,
    (W (Γ i)).res_self ((W (Γ i)).atomOf_mem_Sec (w i))]

/-- Under the postulate, a truth map on a product is determined by its
degrees at tuples of elements. -/
theorem truthMap_ext {n : ℕ} {Γ : Fin n → S} (hM : ∀ i, (W (Γ i)).Materialist)
    {ψ ψ' : TruthMap (ctxSheaf (atomSheaves W) Γ)}
    (h : ∀ w, ψ.val (tup (eltTuple W w)) = ψ'.val (tup (eltTuple W w))) : ψ = ψ' := by
  ext p x
  obtain ⟨w, hp, rfl⟩ := exists_eltTuple_res W hM x
  rw [TruthMap.val_res, TruthMap.val_res, h w]

/-- **Under the postulate, a subobject of a product is determined by its
degrees at tuples of elements.** -/
theorem subobject_ext {n : ℕ} {Γ : Fin n → S} (hM : ∀ i, (W (Γ i)).Materialist)
    {X Y : Subobject (ctxSheaf (atomSheaves W) Γ)}
    (h : ∀ w, (chiMap X).val (tup (eltTuple W w)) = (chiMap Y).val (tup (eltTuple W w))) :
    X = Y := by
  apply (subobjectOrderIso _).injective
  rw [subobjectOrderIso_apply, subobjectOrderIso_apply]
  exact truthMap_ext W hM h

/-- The predicates on a product of objects: degree assignments on tuples of
elements, bounded by existence, that respect identity. For one object these
are the properties of `WorldQuantifiers.lean`. -/
def Predicate {n : ℕ} (Γ : Fin n → S) : Type u :=
  {P : (∀ i, A (Γ i)) → T // (∀ w, P w ≤ Etuple W w) ∧ ∀ w w', P w ⊓ IdTuple W w w' ≤ P w'}

/-- **The maps from a product of objects to the truth values are its
predicates.** Under the postulate, a truth map on `Π_i A_i` is the same thing
as a degree `P(w) ≤ E(w)` for each tuple of elements, with
`P(w) ∩ Id(w, w') ≤ P(w')`. This extends `Appearing.propertyEquiv` to several
variables and several objects. -/
noncomputable def predicateEquiv {n : ℕ} {Γ : Fin n → S} (hM : ∀ i, (W (Γ i)).Materialist) :
    TruthMap (ctxSheaf (atomSheaves W) Γ) ≃ Predicate W Γ where
  toFun ψ := ⟨fun w => ψ.val (tup (eltTuple W w)), fun _ => TruthMap.val_le _ _,
    fun w w' => by
      rw [tupleVal_inf_IdTuple]
      exact inf_le_left⟩
  invFun P := ofDegree W P.val
  left_inv ψ := truthMap_ext W hM fun w => ofDegree_eltTuple W (fun _ => TruthMap.val_le _ _)
    (fun w w' => by
      rw [tupleVal_inf_IdTuple]
      exact inf_le_left) w
  right_inv P := Subtype.ext (funext (ofDegree_eltTuple W P.property.1 P.property.2))

/-- **The subobjects of a product of objects are its predicates**, under the
postulate. -/
noncomputable def subobjectPredicateEquiv {n : ℕ} {Γ : Fin n → S}
    (hM : ∀ i, (W (Γ i)).Materialist) : Subobject (ctxSheaf (atomSheaves W) Γ) ≃ Predicate W Γ :=
  (subobjectOrderIso _).toEquiv.trans (predicateEquiv W hM)

/-! ## Pairs -/

section Pairs

variable {s₁ s₂ : S}

theorem pair_eta (v : ∀ i, A (![s₁, s₂] i)) : pair (s₁ := s₁) (s₂ := s₂) (v 0) (v 1) = v := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rfl
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · rfl
  exact k.elim0

theorem Etuple_two (v : ∀ i, A (![s₁, s₂] i)) :
    Etuple W v = (W s₁).E (v 0) ⊓ (W s₂).E (v 1) := by
  apply le_antisymm
  · exact le_inf (Etuple_le W v 0) (Etuple_le W v 1)
  · exact le_iInf (Fin.forall_fin_two.mpr ⟨inf_le_left, inf_le_right⟩)

theorem IdTuple_two (v v' : ∀ i, A (![s₁, s₂] i)) :
    IdTuple W v v' = (W s₁).Id (v 0) (v' 0) ⊓ (W s₂).Id (v 1) (v' 1) := by
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (iInf_le _ 1)
  · exact le_iInf (Fin.forall_fin_two.mpr ⟨inf_le_left, inf_le_right⟩)

variable {Rel : ∀ m, (Fin m → S) → Type}
  (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf (atomSheaves W) Δ))

theorem relVal_le_left (R : Rel 2 ![s₁, s₂]) (a : A s₁) (b : A s₂) :
    relVal W I R (pair a b) ≤ (W s₁).E a :=
  (relVal_le W I R _).trans (Etuple_le W _ 0)

theorem relVal_le_right (R : Rel 2 ![s₁, s₂]) (a : A s₁) (b : A s₂) :
    relVal W I R (pair a b) ≤ (W s₂).E b :=
  (relVal_le W I R _).trans (Etuple_le W _ 1)

/-- A two-place predicate respects identity in its first argument. -/
theorem relVal_inf_Id_left (R : Rel 2 ![s₁, s₂]) (a a' : A s₁) (b : A s₂) :
    relVal W I R (pair a b) ⊓ (W s₁).Id a a' ≤ relVal W I R (pair a' b) := by
  have h := tupleVal_inf_IdTuple W (chiMap (I 2 ![s₁, s₂] R)) (pair a b) (pair a' b)
  rw [IdTuple_two] at h
  have hb : relVal W I R (pair a b) ≤ (W s₂).Id b b := relVal_le_right W I R a b
  calc relVal W I R (pair a b) ⊓ (W s₁).Id a a'
      ≤ relVal W I R (pair a b) ⊓ ((W s₁).Id a a' ⊓ (W s₂).Id b b) :=
        le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hb))
    _ = relVal W I R (pair a' b) ⊓ ((W s₁).Id a a' ⊓ (W s₂).Id b b) := h
    _ ≤ relVal W I R (pair a' b) := inf_le_left

/-- A two-place predicate respects identity in its second argument. -/
theorem relVal_inf_Id_right (R : Rel 2 ![s₁, s₂]) (a : A s₁) (b b' : A s₂) :
    relVal W I R (pair a b) ⊓ (W s₂).Id b b' ≤ relVal W I R (pair a b') := by
  have h := tupleVal_inf_IdTuple W (chiMap (I 2 ![s₁, s₂] R)) (pair a b) (pair a b')
  rw [IdTuple_two] at h
  have ha : relVal W I R (pair a b) ≤ (W s₁).Id a a := relVal_le_left W I R a b
  calc relVal W I R (pair a b) ⊓ (W s₂).Id b b'
      ≤ relVal W I R (pair a b) ⊓ ((W s₁).Id a a ⊓ (W s₂).Id b b') :=
        le_inf inf_le_left (le_inf (inf_le_left.trans ha) inf_le_right)
    _ = relVal W I R (pair a b') ⊓ ((W s₁).Id a a ⊓ (W s₂).Id b b') := h
    _ ≤ relVal W I R (pair a b') := inf_le_left

end Pairs

/-! ## Equality on an object: the diagonal -/

section Diagonal

variable {G : S → Sheaf (frameTopology T) (Type u)}

/-- A pair of sections, of sorts `s₁` and `s₂`, as a tuple. -/
def pairSec {s₁ s₂ : S} {X : Tᵒᵖ} (x : (G s₁).obj.obj X) (y : (G s₂).obj.obj X) :
    ∀ i, (G (![s₁, s₂] i)).obj.obj X :=
  Fin.cons x (Fin.cons y (fun i => i.elim0) : ∀ i : Fin 1, (G (![s₁, s₂] i.succ)).obj.obj X)

variable (G) in
/-- The diagonal `G s ⟶ G s × G s`, `x ↦ (x, x)`. -/
def diagSorted (s : S) : G s ⟶ ctxSheaf G ![s, s] :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun x => tup (pairSec x x)
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => by
        funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rfl
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · rfl
        exact k.elim0 }

instance diagSorted_mono (s : S) : Mono (diagSorted G s) := by
  have hm : ∀ X, Mono ((diagSorted G s).hom.app X) := fun X =>
    (mono_iff_injective _).mpr fun x y h => congrFun h 0
  have : Mono (diagSorted G s).hom := NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono _ _ _

variable (G) in
/-- **Equality on the object of sort `s`**: the diagonal, as a subobject of
the product of the object with itself. -/
noncomputable def eqSorted (s : S) : Subobject (ctxSheaf G ![s, s]) :=
  Subobject.mk (diagSorted G s)

end Diagonal

/-- **The degree of `b = b'` is `Id(b, b')`**, for the equality of the topos
(the diagonal). No postulate is needed. -/
theorem chiMap_eqSorted_pair (s : S) (b b' : A s) :
    (chiMap (eqSorted (atomSheaves W) s)).val (tup (eltTuple W (pair b b'))) =
      (W s).Id b b' := by
  have hE : Etuple W (pair b b') = (W s).E b ⊓ (W s).E b' := Etuple_two W (pair b b')
  apply le_antisymm
  · set r := (chiMap (eqSorted (atomSheaves W) s)).val (tup (eltTuple W (pair b b')))
    have hr : r ≤ Etuple W (pair b b') := TruthMap.val_le _ _
    obtain ⟨c, hc⟩ := (le_chiMap_mk_iff (diagSorted (atomSheaves W) s) hr _).mp le_rfl
    have h01 : (resTuple (G := atomSheaves W) (Γ := ![s, s]) hr (eltTuple W (pair b b')) 0 :
        ((W s).atomSheaf).obj.obj (op r)) =
          resTuple (G := atomSheaves W) (Γ := ![s, s]) hr (eltTuple W (pair b b')) 1 :=
      (congrFun hc 0).trans (congrFun hc 1).symm
    have h' := congrFun (congrArg Subtype.val h01) b
    change (W s).Id b b ⊓ Etuple W (pair b b') ⊓ r = (W s).Id b' b ⊓ Etuple W (pair b b') ⊓ r
      at h'
    have hEb : r ≤ (W s).Id b b ⊓ Etuple W (pair b b') :=
      le_inf (hr.trans (Etuple_le W (pair b b') 0)) hr
    calc r = (W s).Id b b ⊓ Etuple W (pair b b') ⊓ r := (inf_eq_right.mpr hEb).symm
      _ = (W s).Id b' b ⊓ Etuple W (pair b b') ⊓ r := h'
      _ ≤ (W s).Id b' b := inf_le_left.trans inf_le_left
      _ = (W s).Id b b' := (W s).symm _ _
  · have hle : (W s).Id b b' ≤ Etuple W (pair b b') := by
      rw [hE]
      exact (W s).P1 b b'
    refine (le_chiMap_mk_iff (diagSorted (atomSheaves W) s) hle _).mpr
      ⟨(resTuple (G := atomSheaves W) (Γ := ![s, s]) hle (eltTuple W (pair b b')) 0 :
        ((W s).atomSheaf).obj.obj _), ?_⟩
    change resTuple (G := atomSheaves W) (Γ := ![s, s]) hle (eltTuple W (pair b b')) =
      pairSec _ _
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    swap
    · exact k.elim0
    apply Subtype.ext
    funext y
    change (W s).Id b' y ⊓ Etuple W (pair b b') ⊓ (W s).Id b b' =
      (W s).Id b y ⊓ Etuple W (pair b b') ⊓ (W s).Id b b'
    rw [inf_assoc, inf_assoc, inf_eq_right.mpr hle]
    apply le_antisymm
    · refine le_inf ?_ inf_le_right
      calc (W s).Id b' y ⊓ (W s).Id b b' ≤ (W s).Id b b' ⊓ (W s).Id b' y := (inf_comm _ _).le
        _ ≤ (W s).Id b y := (W s).trans _ _ _
    · refine le_inf ?_ inf_le_right
      calc (W s).Id b y ⊓ (W s).Id b b' ≤ (W s).Id b' b ⊓ (W s).Id b y :=
            le_inf (inf_le_right.trans ((W s).symm _ _).le) inf_le_left
        _ ≤ (W s).Id b' y := (W s).trans _ _ _

/-! ## The graph of a relation -/

section Graph

variable {s₁ s₂ : S}

/-- The degree to which a pair `(a, b)` belongs to the graph of a relation
`ρ`: `β(ρ(a), b)`. -/
def graphDeg (ρ : Relation (W s₁) (W s₂)) (v : ∀ i, A (![s₁, s₂] i)) : T :=
  (W s₂).Id (ρ.toFun (v 0)) (v 1)

theorem graphDeg_le (ρ : Relation (W s₁) (W s₂)) (v : ∀ i, A (![s₁, s₂] i)) :
    graphDeg W ρ v ≤ Etuple W v := by
  refine le_iInf (Fin.forall_fin_two.mpr ⟨?_, (W s₂).Id_le_E_right _ _⟩)
  exact ((W s₂).Id_le_E_left _ _).trans_eq (ρ.map_E (v 0))

/-- The graph respects identity. This is where the postulate on `A` enters,
through P.8: a relation does not create difference. -/
theorem graphDeg_inf_IdTuple (hM₁ : (W s₁).Materialist) (ρ : Relation (W s₁) (W s₂))
    (v v' : ∀ i, A (![s₁, s₂] i)) : graphDeg W ρ v ⊓ IdTuple W v v' ≤ graphDeg W ρ v' := by
  rw [IdTuple_two]
  have h8 := ρ.P8 hM₁ (v 0) (v' 0)
  calc graphDeg W ρ v ⊓ ((W s₁).Id (v 0) (v' 0) ⊓ (W s₂).Id (v 1) (v' 1))
      ≤ ((W s₂).Id (ρ.toFun (v' 0)) (ρ.toFun (v 0)) ⊓ (W s₂).Id (ρ.toFun (v 0)) (v 1)) ⊓
          (W s₂).Id (v 1) (v' 1) :=
        le_inf (le_inf (inf_le_right.trans (inf_le_left.trans (h8.trans ((W s₂).symm _ _).le)))
          inf_le_left) (inf_le_right.trans inf_le_right)
    _ ≤ (W s₂).Id (ρ.toFun (v' 0)) (v 1) ⊓ (W s₂).Id (v 1) (v' 1) :=
        inf_le_inf_right _ ((W s₂).trans _ _ _)
    _ ≤ (W s₂).Id (ρ.toFun (v' 0)) (v' 1) := (W s₂).trans _ _ _

/-- **The graph of a relation**, as a subobject of `A × B`. -/
noncomputable def graphSubobject (ρ : Relation (W s₁) (W s₂)) :
    Subobject (ctxSheaf (atomSheaves W) ![s₁, s₂]) :=
  degreeSubobject W (graphDeg W ρ)

/-- The pair `(a, b)` lies in the graph of `ρ` to the degree `β(ρ(a), b)`. -/
theorem graphSubobject_eltTuple (hM₁ : (W s₁).Materialist) (ρ : Relation (W s₁) (W s₂))
    (v : ∀ i, A (![s₁, s₂] i)) :
    (chiMap (graphSubobject W ρ)).val (tup (eltTuple W v)) = graphDeg W ρ v :=
  degreeSubobject_eltTuple W (graphDeg_le W ρ) (graphDeg_inf_IdTuple W hM₁ ρ) v

end Graph

/-! ## Functionality -/

section Functional

variable {Rel : ∀ m, (Fin m → S) → Type}
  (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf (atomSheaves W) Δ))

theorem le_eval_all_iff {n : ℕ} {Γ : Fin n → S} (s : S)
    (φ : Formula Rel (Fin.cons s Γ : Fin (n + 1) → S)) (w : ∀ i, A (Γ i)) (x : T) :
    x ≤ eval W I (.all s φ) w ↔ x ≤ Etuple W w ∧ ∀ a : A s,
      x ⊓ (W s).E a ≤ eval W I φ (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) := by
  change x ≤ Etuple W w ⊓ ⨅ a : A s, ((W s).E a ⇨
    eval W I φ (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i))) ↔ _
  rw [le_inf_iff, le_iInf_iff]
  simp only [le_himp_iff]

theorem le_eval_imp_iff {n : ℕ} {Γ : Fin n → S} (φ ψ : Formula Rel Γ) (w : ∀ i, A (Γ i))
    (x : T) :
    x ≤ eval W I (.imp φ ψ) w ↔ x ≤ Etuple W w ∧ x ⊓ eval W I φ w ≤ eval W I ψ w := by
  change x ≤ (eval W I φ w ⇨ eval W I ψ w) ⊓ Etuple W w ↔ _
  rw [le_inf_iff, le_himp_iff, and_comm]

theorem eval_and {n : ℕ} {Γ : Fin n → S} (φ ψ : Formula Rel Γ) (w : ∀ i, A (Γ i)) :
    eval W I (.and φ ψ) w = eval W I φ w ⊓ eval W I ψ w := rfl

theorem eval_rel_of_eq {n m : ℕ} {Γ : Fin n → S} {Δ : Fin m → S} (R : Rel m Δ)
    (t : Fin m → Fin n) (h : ∀ i, Γ (t i) = Δ i) (w : ∀ i, A (Γ i)) {v : ∀ i, A (Δ i)}
    (hv : substElt t h w = v) : eval W I (.rel R t h) w = relVal W I R v ⊓ Etuple W w := by
  subst hv
  rfl

variable {s₁ s₂ : S}

/-- "`R` is functional": `(∀x : s₁)(∀y : s₂)(∀y' : s₂) (R(x, y) ∧ R(x, y') ⇒ y = y')`,
where `=` is a relation symbol `EqB` between elements of sort `s₂`. In the
context `y', y, x` the variables are `x = 2`, `y = 1` and `y' = 0`. -/
def functionality (R : Rel 2 ![s₁, s₂]) (EqB : Rel 2 ![s₂, s₂]) :
    Formula Rel (![] : Fin 0 → S) :=
  .all s₁ (.all s₂ (.all s₂ (.imp
    (.and (.rel R ![2, 1] (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
      (.rel R ![2, 0] (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))
    (.rel EqB ![1, 0] (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))))

theorem le_eval_functionality_iff (R : Rel 2 ![s₁, s₂]) (EqB : Rel 2 ![s₂, s₂])
    (w : ∀ i, A ((![] : Fin 0 → S) i)) (x : T) :
    x ≤ eval W I (functionality R EqB) w ↔ ∀ (a : A s₁) (b b' : A s₂),
      x ⊓ (relVal W I R (pair a b) ⊓ relVal W I R (pair a b')) ≤
        relVal W I EqB (pair b b') := by
  rw [functionality, le_eval_all_iff]
  constructor
  · rintro ⟨-, hx⟩ a b b'
    have h3 := ((le_eval_all_iff W I _ _ _ _).mp (((le_eval_all_iff W I _ _ _ _).mp
      (hx a)).2 b)).2 b'
    have h4 := ((le_eval_imp_iff W I _ _ _ _).mp h3).2
    rw [eval_and, eval_rel_of_eq W I R ![2, 1] _ _ (v := pair a b),
      eval_rel_of_eq W I R ![2, 0] _ _ (v := pair a b'),
      eval_rel_of_eq W I EqB ![1, 0] _ _ (v := pair b b')] at h4
    · rw [Etuple_cons, Etuple_cons, Etuple_cons, Etuple_zero] at h4
      have hab := relVal_le_left W I R a b
      have hb := relVal_le_right W I R a b
      have hb' := relVal_le_right W I R a b'
      refine le_trans ?_ (h4.trans inf_le_left)
      refine le_inf (le_inf (le_inf (le_inf inf_le_left (inf_le_right.trans
        (inf_le_left.trans hab))) (inf_le_right.trans (inf_le_left.trans hb)))
        (inf_le_right.trans (inf_le_right.trans hb'))) (le_inf ?_ ?_)
      · exact le_inf (inf_le_right.trans inf_le_left) (le_inf (inf_le_right.trans
          (inf_le_right.trans hb')) (le_inf (inf_le_right.trans (inf_le_left.trans hb))
          (le_inf (inf_le_right.trans (inf_le_left.trans hab)) le_top)))
      · exact le_inf (inf_le_right.trans inf_le_right) (le_inf (inf_le_right.trans
          (inf_le_right.trans hb')) (le_inf (inf_le_right.trans (inf_le_left.trans hb))
          (le_inf (inf_le_right.trans (inf_le_left.trans hab)) le_top)))
    all_goals
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rfl
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · rfl
      exact k.elim0
  · intro H
    refine ⟨by rw [Etuple_zero]; exact le_top, fun a => ?_⟩
    rw [le_eval_all_iff]
    refine ⟨by rw [Etuple_cons, Etuple_zero]; exact le_inf inf_le_right le_top, fun b => ?_⟩
    rw [le_eval_all_iff]
    refine ⟨by
      rw [Etuple_cons, Etuple_cons, Etuple_zero]
      exact le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_right) le_top), fun b' => ?_⟩
    rw [le_eval_imp_iff, eval_and, eval_rel_of_eq W I R ![2, 1] _ _ (v := pair a b),
      eval_rel_of_eq W I R ![2, 0] _ _ (v := pair a b'),
      eval_rel_of_eq W I EqB ![1, 0] _ _ (v := pair b b')]
    · rw [Etuple_cons, Etuple_cons, Etuple_cons, Etuple_zero]
      have hE : x ⊓ (W s₁).E a ⊓ (W s₂).E b ⊓ (W s₂).E b' ≤
          (W s₂).E b' ⊓ ((W s₂).E b ⊓ ((W s₁).E a ⊓ ⊤)) :=
        le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_right)
          (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) le_top))
      refine ⟨hE, le_inf ?_ (inf_le_left.trans hE)⟩
      refine le_trans ?_ (H a b b')
      exact le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
        (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
          (inf_le_right.trans (inf_le_right.trans inf_le_left)))
    all_goals
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rfl
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · rfl
      exact k.elim0

/-- **The degree to which a predicate is functional**: "`R` is functional"
has the value `Π_{a, b, b'} (R(a, b) ∩ R(a, b') ⇒ (b = b'))`. -/
theorem eval_functionality (R : Rel 2 ![s₁, s₂]) (EqB : Rel 2 ![s₂, s₂])
    (w : ∀ i, A ((![] : Fin 0 → S) i)) :
    eval W I (functionality R EqB) w = ⨅ (a : A s₁) (b : A s₂) (b' : A s₂),
      (relVal W I R (pair a b) ⊓ relVal W I R (pair a b') ⇨ relVal W I EqB (pair b b')) := by
  apply le_antisymm
  · refine le_iInf fun a => le_iInf fun b => le_iInf fun b' => le_himp_iff.mpr ?_
    exact (le_eval_functionality_iff W I R EqB w _).mp le_rfl a b b'
  · refine (le_eval_functionality_iff W I R EqB w _).mpr fun a b b' => ?_
    rw [← le_himp_iff]
    exact iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le b' le_rfl))

theorem functional_iff (R : Rel 2 ![s₁, s₂]) (EqB : Rel 2 ![s₂, s₂])
    (w : ∀ i, A ((![] : Fin 0 → S) i)) :
    eval W I (functionality R EqB) w = ⊤ ↔ ∀ (a : A s₁) (b b' : A s₂),
      relVal W I R (pair a b) ⊓ relVal W I R (pair a b') ≤ relVal W I EqB (pair b b') := by
  rw [eq_top_iff, le_eval_functionality_iff]
  simp only [top_inf_eq]

theorem total_iff (R : Rel 2 ![s₁, s₂]) (w : ∀ i, A ((![] : Fin 0 → S) i)) :
    eval W I (totality R) w = ⊤ ↔ ∀ a : A s₁, (W s₁).E a ≤ ⨆ b : A s₂, relVal W I R (pair a b) := by
  rw [eval_totality, iInf_eq_top]
  simp only [himp_eq_top_iff]

/-- **Read literally, totality fails for every predicate.** Badiou's clause for
`∀` (p. 181) gives "every `x` is related to some `y`" the value
`Π_a Σ_b R(a, b)`, which is `µ` as soon as `A` obeys the postulate: its
inexistent element is related to nothing to a positive degree. -/
theorem literal_totality (hM₁ : (W s₁).Materialist) (R : Rel 2 ![s₁, s₂]) :
    ⨅ a : A s₁, ⨆ b : A s₂, relVal W I R (pair a b) = ⊥ := by
  obtain ⟨z, hz⟩ := (W s₁).exists_inexistent hM₁
  exact le_bot_iff.mp (iInf_le_of_le z (iSup_le fun b => (relVal_le_left W I R z b).trans hz.le))

/-! ## Relations are total and functional -/

/-- **The graph of a relation is total**: "every `x` in `A` is related to some
`y` in `B`" has the maximal degree. No postulate is needed. -/
theorem graph_total (R : Rel 2 ![s₁, s₂]) (ρ : Relation (W s₁) (W s₂))
    (hR : ∀ a b, relVal W I R (pair a b) = (W s₂).Id (ρ.toFun a) b)
    (w : ∀ i, A ((![] : Fin 0 → S) i)) : eval W I (totality R) w = ⊤ := by
  refine (total_iff W I R w).mpr fun a => le_iSup_of_le (ρ.toFun a) ?_
  rw [hR]
  exact (ρ.map_E a).ge

/-- **The graph of a relation is functional**, with the maximal degree, when
`=` is interpreted by a predicate of degree `Id` (such as the diagonal,
`chiMap_eqSorted_pair`). No postulate is needed. -/
theorem graph_functional (R : Rel 2 ![s₁, s₂]) (EqB : Rel 2 ![s₂, s₂])
    (ρ : Relation (W s₁) (W s₂)) (hR : ∀ a b, relVal W I R (pair a b) = (W s₂).Id (ρ.toFun a) b)
    (hEq : ∀ b b', relVal W I EqB (pair b b') = (W s₂).Id b b')
    (w : ∀ i, A ((![] : Fin 0 → S) i)) : eval W I (functionality R EqB) w = ⊤ := by
  refine (functional_iff W I R EqB w).mpr fun a b b' => ?_
  rw [hR, hR, hEq]
  calc (W s₂).Id (ρ.toFun a) b ⊓ (W s₂).Id (ρ.toFun a) b'
      = (W s₂).Id b (ρ.toFun a) ⊓ (W s₂).Id (ρ.toFun a) b' := by
        rw [(W s₂).symm (ρ.toFun a) b]
    _ ≤ (W s₂).Id b b' := (W s₂).trans _ _ _

/-! ## Total functional predicates are relations -/

/-- **Every total and functional predicate is the graph of a relation**, when
`B` obeys the postulate of materialism. For each `a`, the degrees `R(a, -)`
form an atom of `B` (functionality is Ax. α.2); the postulate makes it the
atom of an element `ρ(a)`. Totality gives `Eρ(a) = Ea`, and since `R`
respects identity, `ρ` conserves localization. No postulate is needed on
`A`. -/
theorem exists_relation_of_functional (hM₂ : (W s₂).Materialist) (R : Rel 2 ![s₁, s₂])
    (EqB : Rel 2 ![s₂, s₂]) (hEq : ∀ b b', relVal W I EqB (pair b b') = (W s₂).Id b b')
    (w : ∀ i, A ((![] : Fin 0 → S) i)) (htot : eval W I (totality R) w = ⊤)
    (hfun : eval W I (functionality R EqB) w = ⊤) :
    ∃ ρ : Relation (W s₁) (W s₂), ∀ a b, relVal W I R (pair a b) = (W s₂).Id (ρ.toFun a) b := by
  have ht := (total_iff W I R w).mp htot
  have hf := (functional_iff W I R EqB w).mp hfun
  have hatom : ∀ a : A s₁, (W s₂).IsAtom (fun b => relVal W I R (pair a b)) := fun a =>
    ⟨fun x y => relVal_inf_Id_right W I R a x y, fun x y => (hf a x y).trans (hEq x y).le⟩
  choose f hf' using fun a => hM₂ _ (hatom a)
  have spec : ∀ a b, relVal W I R (pair a b) = (W s₂).Id (f a) b := fun a b => congrFun (hf' a) b
  refine ⟨{ toFun := f, map_E := fun a => ?_, map_loc := fun a a' p h => ?_ }, spec⟩
  · apply le_antisymm
    · calc (W s₂).E (f a) = (W s₂).Id (f a) (f a) := rfl
        _ = relVal W I R (pair a (f a)) := (spec a (f a)).symm
        _ ≤ (W s₁).E a := relVal_le_left W I R a (f a)
    · calc (W s₁).E a ≤ ⨆ b, relVal W I R (pair a b) := ht a
        _ ≤ (W s₂).E (f a) := iSup_le fun b => (spec a b).le.trans ((W s₂).Id_le_E_left _ _)
  · change (W s₂).atomOf (f a') = (W s₂).loc (f a) p
    funext y
    change (W s₂).Id (f a') y = (W s₂).Id (f a) y ⊓ p
    rw [← spec, ← spec]
    have hx : ∀ x, (W s₁).Id a' x = (W s₁).Id a x ⊓ p := fun x => congrFun h x
    have hab : (W s₁).Id a a' = (W s₁).E a ⊓ p := by
      rw [(W s₁).symm]
      exact hx a
    have hEa' : (W s₁).E a' = (W s₁).Id a a' ⊓ p := hx a'
    apply le_antisymm
    · have h1 : relVal W I R (pair a' y) ≤ (W s₁).Id a a' ⊓ p :=
        (relVal_le_left W I R a' y).trans hEa'.le
      refine le_inf ?_ (h1.trans inf_le_right)
      calc relVal W I R (pair a' y) ≤ relVal W I R (pair a' y) ⊓ (W s₁).Id a' a :=
            le_inf le_rfl (h1.trans (inf_le_left.trans ((W s₁).symm a a').le))
        _ ≤ relVal W I R (pair a y) := relVal_inf_Id_left W I R a' a y
    · calc relVal W I R (pair a y) ⊓ p ≤ relVal W I R (pair a y) ⊓ (W s₁).Id a a' :=
            le_inf inf_le_left (by
              rw [hab]
              exact inf_le_inf_right p (relVal_le_left W I R a y))
        _ ≤ relVal W I R (pair a' y) := relVal_inf_Id_left W I R a a' y

end Functional

/-! ## The correspondence -/

/-- The symbols of the theory of a function from sort `s₁` to sort `s₂`: its
graph, and equality between elements of sort `s₂`. -/
inductive FunSymbol (s₁ s₂ : S) : ∀ m, (Fin m → S) → Type
  | graph : FunSymbol s₁ s₂ 2 ![s₁, s₂]
  | eq : FunSymbol s₁ s₂ 2 ![s₂, s₂]

section Correspondence

variable {s₁ s₂ : S}

/-- Interpreting the graph symbol by a subobject `X` of `A × B`, and equality
by the diagonal of `B`. -/
noncomputable def funInterp (X : Subobject (ctxSheaf (atomSheaves W) ![s₁, s₂])) :
    ∀ m (Δ : Fin m → S), FunSymbol s₁ s₂ m Δ → Subobject (ctxSheaf (atomSheaves W) Δ)
  | _, _, .graph => X
  | _, _, .eq => eqSorted (atomSheaves W) s₂

theorem relVal_funInterp_eq (X : Subobject (ctxSheaf (atomSheaves W) ![s₁, s₂]))
    (b b' : A s₂) : relVal W (funInterp W X) .eq (pair b b') = (W s₂).Id b b' :=
  chiMap_eqSorted_pair W s₂ b b'

/-- **Badiou's relations are the functional relations of the world's logic.**
Under the postulate of materialism on both objects, a subobject `X` of `A × B`
is the graph of a relation from `A` to `B` (p. 337) iff the world's logic
counts it as total and functional, both with the maximal degree. -/
theorem functional_iff_graph (hM₁ : (W s₁).Materialist) (hM₂ : (W s₂).Materialist)
    (X : Subobject (ctxSheaf (atomSheaves W) ![s₁, s₂])) (w : ∀ i, A ((![] : Fin 0 → S) i)) :
    (eval W (funInterp W X) (totality .graph) w = ⊤ ∧
        eval W (funInterp W X) (functionality .graph .eq) w = ⊤) ↔
      ∃ ρ : Relation (W s₁) (W s₂), X = graphSubobject W ρ := by
  constructor
  · rintro ⟨ht, hf⟩
    obtain ⟨ρ, hρ⟩ := exists_relation_of_functional W (funInterp W X) hM₂ .graph .eq
      (relVal_funInterp_eq W X) w ht hf
    refine ⟨ρ, subobject_ext W (Fin.forall_fin_two.mpr ⟨hM₁, hM₂⟩) fun v => ?_⟩
    rw [graphSubobject_eltTuple W hM₁]
    exact (congrArg (relVal W (funInterp W X) .graph) (pair_eta v)).symm.trans (hρ (v 0) (v 1))
  · rintro ⟨ρ, rfl⟩
    have hR : ∀ a b, relVal W (funInterp W (graphSubobject W ρ)) .graph (pair a b) =
        (W s₂).Id (ρ.toFun a) b := fun a b => graphSubobject_eltTuple W hM₁ ρ (pair a b)
    exact ⟨graph_total W _ _ ρ hR w,
      graph_functional W _ _ _ ρ hR (relVal_funInterp_eq W _) w⟩

/-- **Two relations have the same graph iff they agree up to atoms**
(`Relation.Equiv`, `Repair.lean`). With `functional_iff_graph`: relations taken
up to atoms correspond one to one with the total and functional subobjects of
`A × B`. -/
theorem graphSubobject_eq_iff (hM₁ : (W s₁).Materialist) (hM₂ : (W s₂).Materialist)
    (ρ ρ' : Relation (W s₁) (W s₂)) :
    graphSubobject W ρ = graphSubobject W ρ' ↔ ρ.Equiv ρ' := by
  constructor
  · intro h a
    funext b
    have h' := graphSubobject_eltTuple W hM₁ ρ (pair a b)
    rw [h, graphSubobject_eltTuple W hM₁ ρ' (pair a b)] at h'
    exact h'.symm
  · intro h
    refine subobject_ext W (Fin.forall_fin_two.mpr ⟨hM₁, hM₂⟩) fun v => ?_
    rw [graphSubobject_eltTuple W hM₁, graphSubobject_eltTuple W hM₁]
    exact congrFun (h (v 0)) (v 1)

end Correspondence

/-! ## In the topos -/

/-- **A sentence holds in the topos iff the protocol gives it the maximal
degree**, when every object obeys the postulate. -/
theorem sem_eq_top_iff (hM : ∀ s, (W s).Materialist) {Rel : ∀ m, (Fin m → S) → Type}
    (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf (atomSheaves W) Δ))
    {Γ : Fin 0 → S} (φ : Formula Rel Γ) (w : ∀ i, A (Γ i)) :
    sem I φ = ⊤ ↔ eval W I φ w = ⊤ := by
  constructor
  · intro h
    rw [← sentence_val W hM I φ w, h, chiMap_top, TruthMap.top_val, Etuple_zero]
  · intro h
    refine subobject_ext W (fun i => i.elim0) fun w' => ?_
    have hw : w' = w := funext fun i => i.elim0
    rw [chiMap_top, TruthMap.top_val, sentence_val W hM I φ w', hw, h, Etuple_zero]

/-- **In the topos of a world whose objects obey the postulate, Badiou's
relations are the functional relations**: a subobject `X` of `A × B` is the
graph of a relation iff the topos validates "`X` is total" and "`X` is
functional", with equality the diagonal. -/
theorem functional_iff_graph_sem (hM : ∀ s, (W s).Materialist) {s₁ s₂ : S}
    (X : Subobject (ctxSheaf (atomSheaves W) ![s₁, s₂])) :
    (sem (funInterp W X) (totality .graph) = ⊤ ∧
        sem (funInterp W X) (functionality .graph .eq) = ⊤) ↔
      ∃ ρ : Relation (W s₁) (W s₂), X = graphSubobject W ρ := by
  rw [sem_eq_top_iff W hM _ _ (fun i => i.elim0), sem_eq_top_iff W hM _ _ (fun i => i.elim0)]
  exact functional_iff_graph W (hM s₁) (hM s₂) X _

/-! ## The postulate on `B` is needed -/

/-- A one-point object whose element exists absolutely. -/
def fullPoint : Appearing T PUnit.{u + 1} where
  Id _ _ := ⊤
  symm _ _ := rfl
  trans _ _ _ := le_top

/-- It does not obey the postulate: its atoms of degree below `M` are not
real. -/
theorem fullPoint_not_materialist [Nontrivial T] : ¬ (fullPoint (T := T)).Materialist := by
  intro hM
  obtain ⟨a, ha⟩ := hM (fun _ => ⊥) ⟨fun _ _ => inf_le_left, fun _ _ => le_top⟩
  exact bot_ne_top (congrFun ha a)

/-- The objects of the counterexample: sort `true` is the point whose element
inexists (`point`, `Strict.lean`), sort `false` the full point. -/
def pointPair : ∀ s : Bool, Appearing T ((fun _ => PUnit.{u + 1}) s) :=
  fun s => cond s point fullPoint

/-- **Without the postulate on `B`, a total functional predicate need not be
a relation.** From the inexistent point to the full point, the world's logic
counts every predicate as total and functional, yet there is no relation:
a relation would have to send the inexistent element to an inexistent one
(p. 343), and the full point has none. -/
theorem materialism_needed [Nontrivial T]
    (X : Subobject (ctxSheaf (atomSheaves (pointPair (T := T))) ![true, false]))
    (w : ∀ i, (fun _ => PUnit.{u + 1}) ((![] : Fin 0 → Bool) i)) :
    eval pointPair (funInterp pointPair X) (totality .graph) w = ⊤ ∧
      eval pointPair (funInterp pointPair X) (functionality .graph .eq) w = ⊤ ∧
      IsEmpty (Relation (pointPair (T := T) true) (pointPair false)) := by
  have ht := (total_iff pointPair (funInterp pointPair X) FunSymbol.graph w).mpr
    fun a => bot_le
  have hf := (functional_iff pointPair (funInterp pointPair X) FunSymbol.graph FunSymbol.eq
    w).mpr fun a b b' => inf_le_left.trans
      ((relVal_le_left pointPair (funInterp pointPair X) FunSymbol.graph a b).trans bot_le)
  refine ⟨ht, hf, ⟨fun ρ => ?_⟩⟩
  have h := ρ.map_E PUnit.unit
  exact top_ne_bot h

end Sorted

end LogicsOfWorlds
