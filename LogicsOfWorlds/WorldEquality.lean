import LogicsOfWorlds.WorldFormulas

/-!
# Equality in a world: the degree of identity is the truth value of `x = y`

Badiou's function of appearing assigns a degree to each pair of elements:
"a function Id(x, y)—to be read as 'degree of identity of x and y'" (p. 243).
He insists that this is not identity in being: "The equality a = b that we're
dealing with is not the ontological identity of the elements a and b
considered in their pure multiple-being. It is the identity in appearing, or
the purely logical identity, of the atoms a(x) and b(x)" (p. 259).

A topos has its own equality, the diagonal `G ⟶ G × G`. This file shows that
in the topos of a world it is Badiou's `Id`:

* `eqSubobject G`: the diagonal, as a subobject of `G^2`. A pair of sections
  satisfies `x = y` exactly as far as the two sections agree
  (`le_chiMap_eq_iff`).
* `Appearing.chiMap_eq_eltTuple`: **the truth value of `a = b` is
  `Id(a, b)`**, for any two elements of any `T`-set; no postulate is needed.
* `Appearing.eval_selfEq`: `x = x` has the value `Ex`. Existence is
  self-identity, which is how Badiou defines it (pp. 208, 246).
* `Appearing.eval_existsEq`: `∃y (y = x)` also has the value `Ex`, so
  existence is definable in the world's logic.
* `Appearing.compat_iff_chiMap_eq`: Badiou's compatibility `a ‡ b` (p. 255)
  says that `a = b` is true wherever both exist, and
  `Appearing.atomOf_eq_iff_chiMap_eq`: the two atoms are equal (P.2) iff
  `a = b` is true wherever either exists.
* `Appearing.eval_inf_IdTuple`: **Leibniz's law, graded.** For every formula
  `φ`, `φ(w) ∩ Id(w, w') = φ(w') ∩ Id(w, w')`. So every formula with one free
  variable satisfies Badiou's axiom for components, `α(x) ∩ Id(x, y) ≤ α(y)`
  (p. 248) (`eval_isComponent`), and elements that are absolutely identical
  in the world satisfy every formula to the same degree, even when they are
  distinct in being (`eval_eq_of_IdTuple_eq_top`).
* The law of identity: `∀x (x = x)` is `M` in the topos
  (`eval_lawOfIdentity`), although `Id(x, x) = M` fails for elements, as
  Badiou wants (p. 244). Badiou's clauses read literally give it `µ`
  (`evalLiteral_lawOfIdentity`), and give "something is not identical to
  itself" the value `M` (`evalLiteral_someNonSelfIdentical`; in the topos it
  is `µ`, `eval_someNonSelfIdentical`).
* `subobjectTerminalOrderIso`: the subobjects of `1` are the degrees of `T`
  as ordered sets, not only as sets.
-/

universe u

open CategoryTheory Opposite Limits

namespace LogicsOfWorlds

variable {T : Type u} [Order.Frame T]

/-! ## The global truth values, as an order -/

/-- Over each degree the terminal sheaf has a single section: the restriction
of the point over `M`. -/
theorem terminal_eq_res {p : T}
    (x : (Sheaf.terminal (frameTopology T) Types.isTerminalPUnit).obj.obj (op p)) :
    x = (Sheaf.terminal (frameTopology T) Types.isTerminalPUnit).obj.map
      (homOfLE (le_top : p ≤ ⊤)).op (terminalPt ⊤) := rfl

/-- **The subobjects of `1` are the degrees of `T`, as orders.** The
bijection of `TruthValues.lean` preserves and reflects the order: one global
truth value entails another exactly when its degree is smaller. -/
noncomputable def subobjectTerminalOrderIso :
    Subobject (Sheaf.terminal (frameTopology T) Types.isTerminalPUnit) ≃o T where
  toEquiv := subobjectTerminalEquiv
  map_rel_iff' {X Y} := by
    change (chiMap X).val (terminalPt ⊤) ≤ (chiMap Y).val (terminalPt ⊤) ↔ X ≤ Y
    refine ⟨fun h => le_of_chiMap_le (TruthMap.le_def.mpr fun p x => ?_),
      fun h => TruthMap.le_def.mp (chiMap_mono h) ⊤ (terminalPt ⊤)⟩
    rw [terminal_eq_res x, TruthMap.val_res, TruthMap.val_res]
    exact inf_le_inf_right _ h

/-! ## The subobject a monomorphism defines -/

/-- The truth value of the subobject given by a monomorphism `m`: a section
belongs to it, after restriction to `r`, iff it comes from the source of `m`. -/
theorem le_chiMap_mk_iff {F H : Sheaf (frameTopology T) (Type u)} (m : F ⟶ H) [Mono m]
    {p r : T} (h : r ≤ p) (x : H.obj.obj (op p)) :
    r ≤ (chiMap (Subobject.mk m)).val x ↔
      ∃ b : F.obj.obj (op r), H.obj.map (homOfLE h).op x = m.hom.app (op r) b := by
  rw [le_chiMap_iff _ h]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(Subobject.underlyingIso m).hom.hom.app (op r) a, ha.trans ?_⟩
    exact congrArg (fun φ => φ.hom.app (op r) a) (Subobject.underlyingIso_hom_comp_eq_mk m).symm
  · rintro ⟨b, hb⟩
    refine ⟨(Subobject.underlyingIso m).inv.hom.app (op r) b, hb.trans ?_⟩
    exact (congrArg (fun φ => φ.hom.app (op r) b) (Subobject.underlyingIso_arrow m)).symm

/-! ## Equality in the topos: the diagonal -/

section Diagonal

variable (G : Sheaf (frameTopology T) (Type u))

/-- The diagonal `G ⟶ G^2`, `x ↦ (x, x)`. -/
def diagMap : G ⟶ tupleSheaf G 2 :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun x => tup fun _ => x
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }

instance diagMap_mono : Mono (diagMap G) := by
  have hm : ∀ X, Mono ((diagMap G).hom.app X) := fun X =>
    (mono_iff_injective _).mpr fun x y h => congrFun h 0
  have : Mono (diagMap G).hom := NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono _ _ _

/-- **Equality in the topos**: the diagonal of `G`, as a subobject of `G^2`. -/
noncomputable def eqSubobject : Subobject (tupleSheaf G 2) := Subobject.mk (diagMap G)

/-- **A pair of sections is equal exactly as far as the two agree**: `x = y`
holds after restriction to `r` iff the restrictions of `x` and `y` to `r` are
the same section. -/
theorem le_chiMap_eq_iff {p r : T} (h : r ≤ p) (x : (tupleSheaf G 2).obj.obj (op p)) :
    r ≤ (chiMap (eqSubobject G)).val x ↔
      G.obj.map (homOfLE h).op (untup x 0) = G.obj.map (homOfLE h).op (untup x 1) := by
  rw [eqSubobject, le_chiMap_mk_iff _ h]
  constructor
  · rintro ⟨b, hb⟩
    exact (congrArg (fun v => untup v 0) hb).trans (congrArg (fun v => untup v 1) hb).symm
  · intro hx
    refine ⟨G.obj.map (homOfLE h).op (untup x 0), ?_⟩
    change (fun i => G.obj.map (homOfLE h).op (untup x i)) =
      fun _ => G.obj.map (homOfLE h).op (untup x 0)
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · exact hx.symm
      · exact k.elim0

end Diagonal

/-! ## Equality on the elements of an object -/

namespace Appearing

variable {A : Type u} (W : Appearing T A)

theorem Id_le_Etuple (w : Fin 2 → A) : W.Id (w 0) (w 1) ≤ W.Etuple w := by
  refine le_iInf fun i => ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact W.Id_le_E_left _ _
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact W.Id_le_E_right _ _
    · exact k.elim0

/-- **The truth value of `a = b` is `Id(a, b)`.** In the topos of a world, the
equality of the pair of elements `w = (a, b)` (the diagonal's truth map at
their pair of atoms) is Badiou's degree of identity. No postulate is needed. -/
theorem chiMap_eq_eltTuple (w : Fin 2 → A) :
    (chiMap (eqSubobject W.atomSheaf)).val (tup (W.eltTuple w)) = W.Id (w 0) (w 1) := by
  apply le_antisymm
  · have hr := TruthMap.val_le (chiMap (eqSubobject W.atomSheaf)) (tup (W.eltTuple w))
    have h := (le_chiMap_eq_iff W.atomSheaf hr (tup (W.eltTuple w))).mp le_rfl
    have h' := congrFun (congrArg Subtype.val h) (w 0)
    set r := (chiMap (eqSubobject W.atomSheaf)).val (tup (W.eltTuple w))
    change W.Id (w 0) (w 0) ⊓ W.Etuple w ⊓ r = W.Id (w 1) (w 0) ⊓ W.Etuple w ⊓ r at h'
    have hE : r ≤ W.Id (w 0) (w 0) ⊓ W.Etuple w := le_inf (hr.trans (W.Etuple_le w 0)) hr
    calc r = W.Id (w 0) (w 0) ⊓ W.Etuple w ⊓ r := (inf_eq_right.mpr hE).symm
      _ = W.Id (w 1) (w 0) ⊓ W.Etuple w ⊓ r := h'
      _ ≤ W.Id (w 1) (w 0) := inf_le_left.trans inf_le_left
      _ = W.Id (w 0) (w 1) := W.symm _ _
  · have hle := W.Id_le_Etuple w
    refine (le_chiMap_eq_iff W.atomSheaf hle _).mpr (Subtype.ext (funext fun x => ?_))
    change W.Id (w 0) x ⊓ W.Etuple w ⊓ W.Id (w 0) (w 1) =
      W.Id (w 1) x ⊓ W.Etuple w ⊓ W.Id (w 0) (w 1)
    rw [inf_assoc, inf_assoc, inf_eq_right.mpr hle]
    apply le_antisymm
    · refine le_inf ?_ inf_le_right
      calc W.Id (w 0) x ⊓ W.Id (w 0) (w 1) = W.Id (w 1) (w 0) ⊓ W.Id (w 0) x := by
            rw [W.symm (w 1) (w 0), inf_comm]
        _ ≤ W.Id (w 1) x := W.trans _ _ _
    · exact le_inf ((inf_comm _ _).le.trans (W.trans _ _ _)) inf_le_right

/-- **Compatibility is equality wherever both exist.** Badiou's `a ‡ b`
(p. 255) holds iff `a = b` takes its largest possible value, `Ea ∩ Eb`. -/
theorem compat_iff_chiMap_eq (a b : A) :
    W.Compat a b ↔
      (chiMap (eqSubobject W.atomSheaf)).val (tup (W.eltTuple ![a, b])) = W.E a ⊓ W.E b := by
  rw [chiMap_eq_eltTuple, P3]
  exact ⟨fun h => le_antisymm (W.P1 a b) h, fun h => h.ge⟩

/-- **Equal atoms (P.2) are elements equal wherever either exists**: `a` and
`b` prescribe the same atom iff `a = b` has the value `Ea` and the value
`Eb`. -/
theorem atomOf_eq_iff_chiMap_eq (a b : A) :
    W.atomOf a = W.atomOf b ↔
      (chiMap (eqSubobject W.atomSheaf)).val (tup (W.eltTuple ![a, b])) = W.E a ∧
        (chiMap (eqSubobject W.atomSheaf)).val (tup (W.eltTuple ![a, b])) = W.E b := by
  rw [chiMap_eq_eltTuple, P2]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-! ## Equality in formulas -/

variable {Rel : ℕ → Type}

section EqualitySymbol

variable (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {R : Rel 2}
  (hR : I 2 R = eqSubobject W.atomSheaf)

include hR in
/-- A relation symbol interpreted as equality takes the value `Id`. -/
theorem relVal_of_eq (w : Fin 2 → A) : W.relVal I R w = W.Id (w 0) (w 1) := by
  rw [relVal, hR, chiMap_eq_eltTuple]

/-- `x = x`. -/
def selfEq (R : Rel 2) : Formula Rel 1 := .rel R ![0, 0]

/-- `∃y (y = x)`: in the context `y, x`, the bound `y` is `0` and `x` is `1`. -/
def existsEq (R : Rel 2) : Formula Rel 1 := .ex (.rel R ![0, 1])

theorem Etuple_one (w : Fin 1 → A) : W.Etuple w = W.E (w 0) :=
  iInf_unique _

include hR in
/-- **Existence is self-identity**: `x = x` has the value `Ex`, Badiou's
definition of existence (pp. 208, 246). -/
theorem eval_selfEq (w : Fin 1 → A) : W.eval I (selfEq R) w = W.E (w 0) := by
  rw [selfEq, eval, W.relVal_of_eq I hR, Etuple_one]
  exact inf_idem _

include hR in
/-- **Existence is definable**: `∃y (y = x)` has the value `Ex`. -/
theorem eval_existsEq (w : Fin 1 → A) : W.eval I (existsEq R) w = W.E (w 0) := by
  rw [existsEq, eval]
  have key : ∀ a, W.eval I (.rel R ![0, 1]) (Fin.cons a w : Fin 2 → A) =
      W.Id a (w 0) ⊓ (W.E a ⊓ W.E (w 0)) := fun a => by
    rw [eval, W.relVal_of_eq I hR, Etuple_cons, Etuple_one]
    rfl
  simp only [key]
  apply le_antisymm
  · exact iSup_le fun a => inf_le_right.trans inf_le_right
  · refine le_iSup_of_le (w 0) (le_inf le_rfl (le_inf le_rfl le_rfl))

/-- The law of identity, `∀x (x = x)`. -/
def lawOfIdentity (R : Rel 2) : Formula Rel 0 := .all (selfEq R)

/-- "Something is not identical to itself", `∃x ¬(x = x)`. -/
def someNonSelfIdentical (R : Rel 2) : Formula Rel 0 := .ex (.not (selfEq R))

include hR in
/-- **The law of identity holds absolutely in the world's logic**, although
no element need be absolutely identical to itself. -/
theorem eval_lawOfIdentity : W.eval I (lawOfIdentity R) Fin.elim0 = ⊤ := by
  rw [lawOfIdentity, eval, Etuple_elim0, top_inf_eq]
  simp only [W.eval_selfEq I hR, Fin.cons_zero, himp_self, iInf_top]

include hR in
/-- **"Something is not identical to itself" is absolutely false in the
world's logic.** -/
theorem eval_someNonSelfIdentical : W.eval I (someNonSelfIdentical R) Fin.elim0 = ⊥ := by
  rw [someNonSelfIdentical, eval]
  simp only [eval, W.eval_selfEq I hR, Etuple_cons, Etuple_elim0, Fin.cons_zero, inf_top_eq,
    compl_inf_self, iSup_bot]

include hR in
/-- **Read literally, Badiou's clauses make the law of identity absolutely
false** in every object: the inexistent is a counterexample. -/
theorem evalLiteral_lawOfIdentity (hM : W.Materialist) :
    W.evalLiteral I (lawOfIdentity R) Fin.elim0 = ⊥ := by
  simp only [lawOfIdentity, selfEq, evalLiteral, W.relVal_of_eq I hR, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.cons_zero]
  obtain ⟨z, hz⟩ := W.exists_inexistent hM
  exact le_bot_iff.mp ((iInf_le _ z).trans hz.le)

include hR in
/-- **Read literally, "something is not identical to itself" is absolutely
true** in every object: the inexistent is a witness. -/
theorem evalLiteral_someNonSelfIdentical (hM : W.Materialist) :
    W.evalLiteral I (someNonSelfIdentical R) Fin.elim0 = ⊤ := by
  simp only [someNonSelfIdentical, selfEq, evalLiteral, W.relVal_of_eq I hR,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.cons_zero]
  obtain ⟨z, hz⟩ := W.exists_inexistent hM
  have hz' : W.Id z z = ⊥ := hz
  exact eq_top_iff.mpr (le_iSup_of_le z (by rw [hz', compl_bot]))

end EqualitySymbol

/-! ## Leibniz's law -/

/-- The degree of identity of two tuples, `Π_i Id(w_i, w'_i)`. -/
def IdTuple {n : ℕ} (w w' : Fin n → A) : T := ⨅ i, W.Id (w i) (w' i)

theorem IdTuple_le_left {n : ℕ} (w w' : Fin n → A) : W.IdTuple w w' ≤ W.Etuple w :=
  le_iInf fun i => (iInf_le _ i).trans (W.Id_le_E_left _ _)

theorem IdTuple_le_right {n : ℕ} (w w' : Fin n → A) : W.IdTuple w w' ≤ W.Etuple w' :=
  le_iInf fun i => (iInf_le _ i).trans (W.Id_le_E_right _ _)

/-- **Truth maps respect the identity of tuples**: a truth map on `A^n` takes
the same value at two tuples of elements, as far as they are identical. No
postulate is needed. -/
theorem tupleVal_inf_IdTuple {n : ℕ} (ψ : TruthMap (tupleSheaf W.atomSheaf n))
    (w w' : Fin n → A) :
    ψ.val (tup (W.eltTuple w)) ⊓ W.IdTuple w w' =
      ψ.val (tup (W.eltTuple w')) ⊓ W.IdTuple w w' := by
  rw [← ψ.val_res (W.IdTuple_le_left w w'), ← ψ.val_res (W.IdTuple_le_right w w'),
    tupleSheaf_map_tup, tupleSheaf_map_tup]
  refine W.tupleVal_congr ψ rfl _ _ fun i => funext fun x => ?_
  change W.Id (w i) x ⊓ W.Etuple w ⊓ W.IdTuple w w' =
    W.Id (w' i) x ⊓ W.Etuple w' ⊓ W.IdTuple w w'
  rw [inf_assoc, inf_assoc, inf_eq_right.mpr (W.IdTuple_le_left w w'),
    inf_eq_right.mpr (W.IdTuple_le_right w w')]
  have hq : W.IdTuple w w' ≤ W.Id (w i) (w' i) := iInf_le _ i
  apply le_antisymm
  · refine le_inf ?_ inf_le_right
    calc W.Id (w i) x ⊓ W.IdTuple w w' ≤ W.Id (w' i) (w i) ⊓ W.Id (w i) x :=
          le_inf (inf_le_right.trans (hq.trans (W.symm _ _).le)) inf_le_left
      _ ≤ W.Id (w' i) x := W.trans _ _ _
  · refine le_inf ?_ inf_le_right
    calc W.Id (w' i) x ⊓ W.IdTuple w w' ≤ W.Id (w i) (w' i) ⊓ W.Id (w' i) x :=
          le_inf (inf_le_right.trans hq) inf_le_left
      _ ≤ W.Id (w i) x := W.trans _ _ _

/-- Under the postulate, the protocol value of a formula is the value of its
truth map at the tuple. -/
theorem eval_eq_chiMap (hM : W.Materialist)
    (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {n : ℕ} (φ : Formula Rel n)
    (w : Fin n → A) : W.eval I φ w = (chiMap (sem I φ)).val (tup (W.eltTuple w)) :=
  ((chiMap_sem_val I φ _).trans (W.force_eltTuple hM I φ w)).symm

/-- **Leibniz's law, graded**: every formula takes the same value at two
tuples of elements, as far as the tuples are identical,
`φ(w) ∩ Id(w, w') = φ(w') ∩ Id(w, w')`. -/
theorem eval_inf_IdTuple (hM : W.Materialist)
    (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {n : ℕ} (φ : Formula Rel n)
    (w w' : Fin n → A) :
    W.eval I φ w ⊓ W.IdTuple w w' = W.eval I φ w' ⊓ W.IdTuple w w' := by
  rw [W.eval_eq_chiMap hM, W.eval_eq_chiMap hM]
  exact W.tupleVal_inf_IdTuple _ w w'

/-- **Every formula with one free variable is a phenomenal component**: it
satisfies Badiou's axiom `α(x) ∩ Id(x, y) ≤ α(y)` (Ax. α.1, p. 248). -/
theorem eval_isComponent (hM : W.Materialist)
    (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) (φ : Formula Rel 1) (x y : A) :
    W.eval I φ ![x] ⊓ W.Id x y ≤ W.eval I φ ![y] := by
  have h := W.eval_inf_IdTuple hM I φ ![x] ![y]
  have hId : W.IdTuple ![x] ![y] = W.Id x y := iInf_unique _
  rw [hId] at h
  exact h.le.trans inf_le_left

/-- **Absolutely identical elements are indiscernible**: tuples whose degree
of identity is `M` satisfy every formula to the same degree, even when they
are distinct in being. -/
theorem eval_eq_of_IdTuple_eq_top (hM : W.Materialist)
    (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {n : ℕ} (φ : Formula Rel n)
    {w w' : Fin n → A} (h : W.IdTuple w w' = ⊤) : W.eval I φ w = W.eval I φ w' := by
  have key := W.eval_inf_IdTuple hM I φ w w'
  rwa [h, inf_top_eq, inf_top_eq] at key

end Appearing

end LogicsOfWorlds
