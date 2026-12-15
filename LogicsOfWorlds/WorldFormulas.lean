import LogicsOfWorlds.WorldQuantifiers
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Formulas in a world: relations and nested quantifiers

At the end of his account of the quantifiers Badiou turns to relations
`ℜ(x, y)` and to nested quantifiers such as `(∀x)(∃y)(∀z) ℜ(x, y, z)`. The
general presentation "is replete with extraordinarily bothersome subtleties
of notation, especially when it is a question of dealing in detail with
quantifiers … you need to be very careful! … But it can be done"
(pp. 181–182).

This file does it. First-order formulas over relation symbols of any arity
get two meanings, and the two are proved equal:

* **In the topos** (`sem`): a formula with `n` free variables is a subobject
  of the product `G^n` (`tupleSheaf`, `tupleSheafIsLimit`), built only from
  the topos structure: pullback for atomic formulas, the lattice and Heyting
  operations of subobjects for the connectives, image and universal
  quantification along `G^(n+1) ⟶ G^n` for the quantifiers.
* **By forcing** (`force`): a degree for each tuple of sections, clause by
  clause (`chiMap_sem_val`, the Kripke–Joyal semantics of a sheaf topos on a
  frame).

For an object `(A, Id)` under the postulate of materialism, the forcing
values at tuples of elements are computed by a protocol on elements
(`Appearing.eval`, `Appearing.force_eltTuple`): Badiou's operations, with the
existence `E(w) = Π_i E(w_i)` of the tuple written in where his own clauses
leave it out:

* `ℜ(t(w))` takes the value `ℜ(t(w)) ∩ E(w)`;
* "and", "or" are conjunction and union;
* "implies" and "not" are dependence and reverse, cut to `E(w)`;
* `∃x φ(x, w)` is `Σ_a φ(a, w)`;
* `∀x φ(x, w)` is `E(w) ∩ Π_a (Ea ⇒ φ(a, w))`.

So the protocol of p. 182 exists, it is the topos's own, and it is Badiou's
envelope and counter-envelope with existence written in. His own example is
worked out in `Appearing.eval_example`: `(∀x)(∃y)(∀z) ℜ(x, y, z)` has the
value `Π_a (Ea ⇒ Σ_b (Ea ∩ Eb ∩ Π_c (Ec ⇒ ℜ(a, b, c))))`.

Badiou's clauses read literally, with no existence anywhere
(`Appearing.evalLiteral`), get two sentences exactly backwards in every
object. With `R(x)` meaning "`x` exists": "everything exists" is `M` in the
topos (`eval_everythingExists`) and `µ` literally
(`evalLiteral_everythingExists`); "something does not exist" is `µ` in the
topos (`eval_somethingInexists`) and `M` literally
(`evalLiteral_somethingInexists`). In both cases the inexistent decides the
literal value.
-/

universe u

open CategoryTheory Opposite Limits

namespace LogicsOfWorlds

variable {T : Type u} [Order.Frame T]

/-! ## Tuples of sections -/

namespace FrameSheaf

/-- Tuples of sections indexed by `κ`: the elementary sheaf `S^κ`. -/
def pi (S : FrameSheaf T) (κ : Type) : FrameSheaf T where
  F p := κ → S.F p
  res h v := fun i => S.res h (v i)
  res_refl v := funext fun i => S.res_refl (v i)
  res_res hqp hrq v := funext fun i => S.res_res hqp hrq (v i)
  ext r hr hsup v v' h :=
    funext fun i => S.ext r hr hsup (v i) (v' i) fun j => congrFun (h j) i
  glue r s hs := by
    have key : ∀ i : κ, ∃ g : S.F (⨆ j, r j), ∀ j, S.res (le_iSup r j) g = s j i :=
      fun i => S.glue r (fun j => s j i) fun j k => congrFun (hs j k) i
    choose g hg using key
    exact ⟨g, fun j => funext fun i => hg i j⟩

end FrameSheaf

/-- The sheaf `G^n` of `n`-tuples of sections of `G`. -/
def tupleSheaf (G : Sheaf (frameTopology T) (Type u)) (n : ℕ) :
    Sheaf (frameTopology T) (Type u) :=
  ((FrameSheaf.ofSheaf G).pi (Fin n)).toSheaf

section Tuples

variable {G : Sheaf (frameTopology T) (Type u)} {n : ℕ}

/-- A tuple of sections over `p`, as a section of `G^n`. -/
def tup {p : T} (v : Fin n → G.obj.obj (op p)) : (tupleSheaf G n).obj.obj (op p) := v

/-- The components of a section of `G^n`. -/
def untup {p : T} (x : (tupleSheaf G n).obj.obj (op p)) : Fin n → G.obj.obj (op p) := x

/-- Restriction of a tuple, component by component. -/
def resTuple {p r : T} (h : r ≤ p) (v : Fin n → G.obj.obj (op p)) :
    Fin n → G.obj.obj (op r) :=
  fun i => G.obj.map (homOfLE h).op (v i)

theorem tupleSheaf_map_tup {p r : T} (h : r ≤ p) (v : Fin n → G.obj.obj (op p)) :
    (tupleSheaf G n).obj.map (homOfLE h).op (tup v) = tup (resTuple h v) := rfl

variable (G) in
/-- **Substitution of variables**: `t : Fin m → Fin n` sends an `n`-tuple `v`
to the `m`-tuple `i ↦ v (t i)`. -/
def substMap {m n : ℕ} (t : Fin m → Fin n) : tupleSheaf G n ⟶ tupleSheaf G m :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun x => tup fun i => untup x (t i)
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }

theorem substMap_app {m : ℕ} (t : Fin m → Fin n) {p : T} (v : Fin n → G.obj.obj (op p)) :
    (substMap G t).hom.app (op p) (tup v) = tup fun i => v (t i) := rfl

variable (G) in
/-- Forgetting the variable `0`, the one bound by the innermost quantifier. -/
abbrev tailMap (n : ℕ) : tupleSheaf G (n + 1) ⟶ tupleSheaf G n := substMap G Fin.succ

variable (G) in
/-- The `i`-th projection `G^n ⟶ G`. -/
def projMap (i : Fin n) : tupleSheaf G n ⟶ G :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun x => untup x i
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }

/-- Substitution is the map whose projections are the projections it picks. -/
theorem substMap_projMap {m : ℕ} (t : Fin m → Fin n) (i : Fin m) :
    substMap G t ≫ projMap G i = projMap G (t i) := rfl

variable (G) in
/-- **`G^n` is the product of `n` copies of `G`** in the category of sheaves,
with the projections `projMap`. So `substMap` and `tailMap` are the maps
between products that the topos itself provides. -/
def tupleSheafIsLimit (n : ℕ) : IsLimit (Fan.mk (tupleSheaf G n) (projMap G)) :=
  Fan.IsLimit.mk _
    (fun s => ObjectProperty.homMk
      { app := fun p => ↾fun x => tup fun i => (s.proj i).hom.app p x
        naturality := fun p q f => ConcreteCategory.hom_ext _ _ fun x => by
          change (fun i => (s.proj i).hom.app q (s.pt.obj.map f x)) =
            fun i => G.obj.map (homOfLE (leOfHom f.unop)).op ((s.proj i).hom.app p x)
          funext i
          rw [NatTrans.naturality_apply]
          rfl })
    (fun _ _ => rfl)
    (fun s m hm => Sheaf.hom_ext (NatTrans.ext (funext fun p =>
      ConcreteCategory.hom_ext _ _ fun x => by
        change untup (m.hom.app p x) = fun i => (s.proj i).hom.app p x
        funext i
        exact congrArg (fun φ => φ.hom.app p x) (hm i))))

/-- A section of `G^(n+1)` that lies over a restriction of `v` is a section
`a` followed by that restriction. -/
theorem eq_cons_of_tail {p r : T} {h : r ≤ p} {v : Fin n → G.obj.obj (op p)}
    {x : (tupleSheaf G (n + 1)).obj.obj (op r)}
    (hx : (tailMap G n).hom.app (op r) x = (tupleSheaf G n).obj.map (homOfLE h).op (tup v)) :
    x = tup (Fin.cons (untup x 0) (resTuple h v)) := by
  have ht : (fun i : Fin n => untup x i.succ) = resTuple h v := hx
  rw [← ht]
  exact (Fin.cons_self_tail (untup x)).symm

theorem tail_cons {p r : T} (a : G.obj.obj (op r)) (h : r ≤ p)
    (v : Fin n → G.obj.obj (op p)) :
    (tailMap G n).hom.app (op r) (tup (Fin.cons a (resTuple h v))) =
      (tupleSheaf G n).obj.map (homOfLE h).op (tup v) := by
  change tup (fun i => (Fin.cons a (resTuple h v) : Fin (n + 1) → _) i.succ) = tup (resTuple h v)
  exact congrArg tup (funext fun i => by rw [Fin.cons_succ])

end Tuples

/-! ## First-order formulas -/

/-- First-order formulas with `n` free variables, over relation symbols
`Rel m` of each arity `m`. Variables are de Bruijn indices: `0` is the
variable bound by the innermost quantifier. An atomic formula `rel R t` is
`R(x_{t 0}, …, x_{t (m-1)})`. -/
inductive Formula (Rel : ℕ → Type) : ℕ → Type
  | rel {n m : ℕ} (R : Rel m) (t : Fin m → Fin n) : Formula Rel n
  | and {n : ℕ} (φ ψ : Formula Rel n) : Formula Rel n
  | or {n : ℕ} (φ ψ : Formula Rel n) : Formula Rel n
  | imp {n : ℕ} (φ ψ : Formula Rel n) : Formula Rel n
  | not {n : ℕ} (φ : Formula Rel n) : Formula Rel n
  | ex {n : ℕ} (φ : Formula Rel (n + 1)) : Formula Rel n
  | all {n : ℕ} (φ : Formula Rel (n + 1)) : Formula Rel n

variable {Rel : ℕ → Type} {G : Sheaf (frameTopology T) (Type u)}

/-- **The meaning of a formula in the topos**: a subobject of `G^n`, given an
interpretation `I` of each relation symbol as a subobject. Atomic formulas
are pullbacks, the connectives are the operations on subobjects
(`WorldLogic.lean`), and the quantifiers are the image and the universal
quantification along `G^(n+1) ⟶ G^n` (`WorldQuantifiers.lean`). -/
noncomputable def sem (I : ∀ m, Rel m → Subobject (tupleSheaf G m)) :
    ∀ {n : ℕ}, Formula Rel n → Subobject (tupleSheaf G n)
  | _, .rel R t => (Subobject.pullback (substMap G t)).obj (I _ R)
  | _, .and φ ψ => sem I φ ⊓ sem I ψ
  | _, .or φ ψ => sem I φ ⊔ sem I ψ
  | _, .imp φ ψ => subobjectHImp (sem I φ) (sem I ψ)
  | _, .not φ => subobjectCompl (sem I φ)
  | _, .ex φ => (Subobject.exists (tailMap G _)).obj (sem I φ)
  | _, .all φ => subobjectForall (tailMap G _) (sem I φ)

/-- **Forcing values**, clause by clause: the degree to which a tuple `v` of
sections over `p` satisfies a formula. -/
noncomputable def force (I : ∀ m, Rel m → Subobject (tupleSheaf G m)) :
    ∀ {n : ℕ}, Formula Rel n → ∀ {p : T}, (Fin n → G.obj.obj (op p)) → T
  | _, .rel R t, _, v => (chiMap (I _ R)).val (tup fun i => v (t i))
  | _, .and φ ψ, _, v => force I φ v ⊓ force I ψ v
  | _, .or φ ψ, _, v => force I φ v ⊔ force I ψ v
  | _, .imp φ ψ, p, v => (force I φ v ⇨ force I ψ v) ⊓ p
  | _, .not φ, p, v => (force I φ v)ᶜ ⊓ p
  | _, .ex φ, p, v => ⨆ (r : T) (h : r ≤ p) (a : G.obj.obj (op r)),
      force I φ (Fin.cons a (resTuple h v) : Fin _ → G.obj.obj (op r))
  | _, .all φ, p, v => p ⊓ ⨅ (s : T) (h : s ≤ p) (a : G.obj.obj (op s)),
      (s ⇨ force I φ (Fin.cons a (resTuple h v) : Fin _ → G.obj.obj (op s)))

/-- **The topos meaning of a formula is computed by forcing**: at every tuple
of sections, the truth map of `sem I φ` takes the forcing value. -/
theorem chiMap_sem_val (I : ∀ m, Rel m → Subobject (tupleSheaf G m)) {n : ℕ}
    (φ : Formula Rel n) :
    ∀ {p : T} (v : Fin n → G.obj.obj (op p)), (chiMap (sem I φ)).val (tup v) = force I φ v := by
  induction φ with
  | rel R t =>
    intro p v
    change (chiMap ((Subobject.pullback (substMap G t)).obj (I _ R))).val (tup v) = _
    rw [chiMap_pullback]
    rfl
  | and φ ψ ihφ ihψ =>
    intro p v
    change (chiMap (sem I φ ⊓ sem I ψ)).val (tup v) = force I φ v ⊓ force I ψ v
    rw [chiMap_inf, TruthMap.inf_val, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    intro p v
    change (chiMap (sem I φ ⊔ sem I ψ)).val (tup v) = force I φ v ⊔ force I ψ v
    rw [chiMap_sup, TruthMap.sup_val, ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    intro p v
    change (chiMap (subobjectHImp (sem I φ) (sem I ψ))).val (tup v) =
      (force I φ v ⇨ force I ψ v) ⊓ p
    rw [chiMap_subobjectHImp, TruthMap.himp_val, ihφ, ihψ]
  | not φ ih =>
    intro p v
    change (chiMap (subobjectCompl (sem I φ))).val (tup v) = (force I φ v)ᶜ ⊓ p
    rw [chiMap_subobjectCompl, TruthMap.compl_val, ih]
  | ex φ ih =>
    intro p v
    change (chiMap ((Subobject.exists (tailMap G _)).obj (sem I φ))).val (tup v) =
      ⨆ (r : T) (h : r ≤ p) (a : G.obj.obj (op r)), force I φ (Fin.cons a (resTuple h v))
    rw [chiMap_exists, TruthMap.existsMap_val]
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨r, h, x, hx, rfl⟩
      rw [eq_cons_of_tail hx, ih]
      exact le_iSup_of_le r (le_iSup_of_le h (le_iSup_of_le (untup x 0) le_rfl))
    · refine iSup_le fun r => iSup_le fun h => iSup_le fun a => ?_
      rw [← ih]
      exact TruthMap.le_existsVal _ _ h (tup v) (tup (Fin.cons a (resTuple h v)))
        (tail_cons a h v)
  | all φ ih =>
    intro p v
    change (chiMap (subobjectForall (tailMap G _) (sem I φ))).val (tup v) =
      p ⊓ ⨅ (s : T) (h : s ≤ p) (a : G.obj.obj (op s)),
        (s ⇨ force I φ (Fin.cons a (resTuple h v)))
    rw [chiMap_subobjectForall, TruthMap.forallMap_val, TruthMap.forallVal]
    congr 1
    apply le_antisymm
    · refine le_iInf fun s => le_iInf fun h => le_iInf fun a => sInf_le ?_
      exact ⟨s, h, tup (Fin.cons a (resTuple h v)), tail_cons a h v, by rw [ih]⟩
    · refine le_sInf ?_
      rintro _ ⟨s, h, x, hx, rfl⟩
      rw [eq_cons_of_tail hx, ih]
      exact iInf_le_of_le s (iInf_le_of_le h (iInf_le_of_le (untup x 0) le_rfl))

theorem force_le (I : ∀ m, Rel m → Subobject (tupleSheaf G m)) {n : ℕ} (φ : Formula Rel n)
    {p : T} (v : Fin n → G.obj.obj (op p)) : force I φ v ≤ p :=
  (chiMap_sem_val I φ v).symm.le.trans (TruthMap.val_le _ _)

/-! ## The protocol on the elements of an object -/

namespace Appearing

variable {A : Type u} (W : Appearing T A)

/-- The existence of a tuple of elements, `E(w) = Π_i E(w_i)` (`M` for the
empty tuple). -/
def Etuple {n : ℕ} (w : Fin n → A) : T := ⨅ i, W.E (w i)

theorem Etuple_le {n : ℕ} (w : Fin n → A) (i : Fin n) : W.Etuple w ≤ W.E (w i) :=
  iInf_le (fun i => W.E (w i)) i

theorem Etuple_elim0 : W.Etuple (Fin.elim0 : Fin 0 → A) = ⊤ :=
  iInf_of_empty _

theorem Etuple_cons {n : ℕ} (a : A) (w : Fin n → A) :
    W.Etuple (Fin.cons a w : Fin (n + 1) → A) = W.E a ⊓ W.Etuple w := by
  apply le_antisymm
  · refine le_inf ((W.Etuple_le _ 0).trans_eq (by rw [Fin.cons_zero])) (le_iInf fun i => ?_)
    exact (W.Etuple_le _ i.succ).trans_eq (by rw [Fin.cons_succ])
  · refine le_iInf fun i => ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [Fin.cons_zero]
      exact inf_le_left
    · rw [Fin.cons_succ]
      exact inf_le_right.trans (W.Etuple_le w j)

/-- The section of `A^n` that a tuple of elements gives: their atoms,
localized to the existence of the tuple. -/
def eltTuple {n : ℕ} (w : Fin n → A) : Fin n → W.atomSheaf.obj.obj (op (W.Etuple w)) :=
  fun i => ⟨res (W.atomOf (w i)) (W.Etuple w),
    W.res_mem (W.atomOf_mem_Sec (w i)) (W.Etuple_le w i)⟩

variable {Rel : ℕ → Type}

/-- The degree to which the relation symbol `R` holds of a tuple of
elements: Badiou's `ℜ(a, b, …)`. -/
noncomputable def relVal (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {m : ℕ}
    (R : Rel m) (w : Fin m → A) : T :=
  (chiMap (I m R)).val (tup (W.eltTuple w))

/-- **The protocol of evaluation on elements.** Badiou's operations, with
the existence `E(w)` of the tuple written in: "and" and "or" are conjunction
and union, "implies" and "not" are dependence and reverse cut to `E(w)`,
"there exists" is the envelope over the elements, and "for all" is the
counter-envelope of `Ea ⇒ φ(a, w)`. -/
noncomputable def eval (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) :
    ∀ {n : ℕ}, Formula Rel n → (Fin n → A) → T
  | _, .rel R t, w => W.relVal I R (fun i => w (t i)) ⊓ W.Etuple w
  | _, .and φ ψ, w => eval I φ w ⊓ eval I ψ w
  | _, .or φ ψ, w => eval I φ w ⊔ eval I ψ w
  | _, .imp φ ψ, w => (eval I φ w ⇨ eval I ψ w) ⊓ W.Etuple w
  | _, .not φ, w => (eval I φ w)ᶜ ⊓ W.Etuple w
  | _, .ex φ, w => ⨆ a, eval I φ (Fin.cons a w)
  | _, .all φ, w => W.Etuple w ⊓ ⨅ a, (W.E a ⇨ eval I φ (Fin.cons a w))

/-- A truth map on `A^n` takes the same value at two tuples of atoms over
the same degree. -/
theorem tupleVal_congr {n : ℕ} (ψ : TruthMap (tupleSheaf W.atomSheaf n)) {p p' : T}
    (hp : p = p') (x : Fin n → W.atomSheaf.obj.obj (op p))
    (x' : Fin n → W.atomSheaf.obj.obj (op p')) (h : ∀ i, (x i).val = (x' i).val) :
    ψ.val (tup x) = ψ.val (tup x') := by
  subst hp
  rw [show x = x' from funext fun i => Subtype.ext (h i)]

/-- Joining `a` to the tuple `w`, as sections: a section `b` over
`r = E(a, w)` whose atom is that of `a`, followed by the tuple `w` restricted
to `r`, has the same values as the section of the tuple `(a, w)`. -/
theorem force_cons_eq (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {n : ℕ}
    (φ : Formula Rel (n + 1)) (a : A) (w : Fin n → A) {r : T} (h : r ≤ W.Etuple w)
    (hr : r = W.Etuple (Fin.cons a w : Fin (n + 1) → A)) (b : W.atomSheaf.obj.obj (op r))
    (hb : b.val = res (W.atomOf a) r) :
    force I φ (Fin.cons b (resTuple h (W.eltTuple w)) : Fin (n + 1) → _) =
      force I φ (W.eltTuple (Fin.cons a w : Fin (n + 1) → A)) := by
  rw [← chiMap_sem_val, ← chiMap_sem_val]
  refine W.tupleVal_congr _ hr _ _ fun i => ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [Fin.cons_zero, hb]
    change res (W.atomOf a) r =
      res (W.atomOf ((Fin.cons a w : Fin (n + 1) → A) 0)) (W.Etuple (Fin.cons a w))
    rw [Fin.cons_zero, ← hr]
  · rw [Fin.cons_succ]
    change res (res (W.atomOf (w j)) (W.Etuple w)) r =
      res (W.atomOf ((Fin.cons a w : Fin (n + 1) → A) j.succ)) (W.Etuple (Fin.cons a w))
    rw [res_res, inf_eq_right.mpr h, Fin.cons_succ, ← hr]

/-- **The protocol computes the topos values.** For an object under the
postulate of materialism, the forcing value of a formula at the section of a
tuple of elements is `eval`. -/
theorem force_eltTuple (hM : W.Materialist)
    (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {n : ℕ} (φ : Formula Rel n) :
    ∀ w : Fin n → A, force I φ (W.eltTuple w) = W.eval I φ w := by
  induction φ with
  | rel R t =>
    intro w
    change (chiMap (I _ R)).val (tup fun i => W.eltTuple w (t i)) =
      (chiMap (I _ R)).val (tup (W.eltTuple fun i => w (t i))) ⊓ W.Etuple w
    have hle : W.Etuple w ≤ W.Etuple (fun i => w (t i)) :=
      le_iInf fun i => W.Etuple_le w (t i)
    rw [← TruthMap.val_res _ hle, tupleSheaf_map_tup]
    refine W.tupleVal_congr _ rfl _ _ fun i => ?_
    change res (W.atomOf (w (t i))) (W.Etuple w) =
      res (res (W.atomOf (w (t i))) (W.Etuple fun i => w (t i))) (W.Etuple w)
    rw [res_res, inf_eq_right.mpr hle]
  | and φ ψ ihφ ihψ =>
    intro w
    change force I φ _ ⊓ force I ψ _ = W.eval I φ w ⊓ W.eval I ψ w
    rw [ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    intro w
    change force I φ _ ⊔ force I ψ _ = W.eval I φ w ⊔ W.eval I ψ w
    rw [ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    intro w
    change (force I φ _ ⇨ force I ψ _) ⊓ _ = (W.eval I φ w ⇨ W.eval I ψ w) ⊓ W.Etuple w
    rw [ihφ, ihψ]
  | not φ ih =>
    intro w
    change (force I φ _)ᶜ ⊓ _ = (W.eval I φ w)ᶜ ⊓ W.Etuple w
    rw [ih]
  | ex φ ih =>
    intro w
    change (⨆ (r : T) (h : r ≤ W.Etuple w) (b : W.atomSheaf.obj.obj (op r)),
        force I φ (Fin.cons b (resTuple h (W.eltTuple w)))) = ⨆ a, W.eval I φ (Fin.cons a w)
    apply le_antisymm
    · refine iSup_le fun r => iSup_le fun h => iSup_le fun b => ?_
      obtain ⟨a, hra, hba⟩ := W.exists_eltSection hM b
      have hr : r = W.Etuple (Fin.cons a w) := by
        rw [Etuple_cons, ← hra, inf_eq_left.mpr h]
      have hb : b.val = res (W.atomOf a) r := by
        rw [hba, hra, W.res_self (W.atomOf_mem_Sec a)]
      rw [W.force_cons_eq I φ a w h hr b hb, ih]
      exact le_iSup_of_le a le_rfl
    · refine iSup_le fun a => ?_
      have h : W.Etuple (Fin.cons a w) ≤ W.Etuple w := by
        rw [Etuple_cons]
        exact inf_le_right
      have hEa : W.Etuple (Fin.cons a w) ≤ W.E a := by
        rw [Etuple_cons]
        exact inf_le_left
      let b : W.atomSheaf.obj.obj (op (W.Etuple (Fin.cons a w))) :=
        ⟨res (W.atomOf a) _, W.res_mem (W.atomOf_mem_Sec a) hEa⟩
      rw [← ih, ← W.force_cons_eq I φ a w h rfl b rfl]
      exact le_iSup_of_le _ (le_iSup_of_le h (le_iSup_of_le b le_rfl))
  | all φ ih =>
    intro w
    change W.Etuple w ⊓ (⨅ (s : T) (h : s ≤ W.Etuple w) (b : W.atomSheaf.obj.obj (op s)),
        (s ⇨ force I φ (Fin.cons b (resTuple h (W.eltTuple w))))) =
      W.Etuple w ⊓ ⨅ a, (W.E a ⇨ W.eval I φ (Fin.cons a w))
    apply le_antisymm
    · refine le_inf inf_le_left (le_iInf fun a => ?_)
      have hr : W.Etuple (Fin.cons a w) = W.E a ⊓ W.Etuple w := W.Etuple_cons a w
      have h : W.Etuple (Fin.cons a w) ≤ W.Etuple w := hr.le.trans inf_le_right
      have hEa : W.Etuple (Fin.cons a w) ≤ W.E a := hr.le.trans inf_le_left
      let b : W.atomSheaf.obj.obj (op (W.Etuple (Fin.cons a w))) :=
        ⟨res (W.atomOf a) _, W.res_mem (W.atomOf_mem_Sec a) hEa⟩
      have key := W.force_cons_eq I φ a w h rfl b rfl
      rw [ih] at key
      rw [le_himp_iff]
      calc (W.Etuple w ⊓ ⨅ (s : T) (h : s ≤ W.Etuple w) (b : W.atomSheaf.obj.obj (op s)),
              (s ⇨ force I φ (Fin.cons b (resTuple h (W.eltTuple w))))) ⊓ W.E a
          ≤ W.Etuple (Fin.cons a w) ⊓
              (W.Etuple (Fin.cons a w) ⇨ W.eval I φ (Fin.cons a w)) := by
            refine le_inf ?_ ?_
            · rw [hr]
              exact le_inf inf_le_right (inf_le_left.trans inf_le_left)
            · refine inf_le_left.trans (inf_le_right.trans ?_)
              rw [← key]
              exact iInf_le_of_le _ (iInf_le_of_le h (iInf_le_of_le b le_rfl))
        _ ≤ W.eval I φ (Fin.cons a w) := inf_himp_le
    · refine le_inf inf_le_left (le_iInf fun s => le_iInf fun h => le_iInf fun b => ?_)
      obtain ⟨a, hsa, hba⟩ := W.exists_eltSection hM b
      have hr : s = W.Etuple (Fin.cons a w) := by
        rw [Etuple_cons, ← hsa, inf_eq_left.mpr h]
      have hb : b.val = res (W.atomOf a) s := by
        rw [hba, hsa, W.res_self (W.atomOf_mem_Sec a)]
      rw [W.force_cons_eq I φ a w h hr b hb, ih, hsa]
      exact inf_le_right.trans (iInf_le _ a)

/-- **The value of a sentence** is the protocol at the empty tuple, whose
existence is `M`. -/
theorem sentence_val (hM : W.Materialist)
    (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) (φ : Formula Rel 0) :
    (chiMap (sem I φ)).val (tup (W.eltTuple Fin.elim0)) = W.eval I φ Fin.elim0 :=
  (chiMap_sem_val I φ _).trans (W.force_eltTuple hM I φ Fin.elim0)

theorem relVal_le (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {m : ℕ}
    (R : Rel m) (w : Fin m → A) : W.relVal I R w ≤ W.Etuple w :=
  TruthMap.val_le _ _

/-- Badiou's example (p. 182): `(∀x)(∃y)(∀z) ℜ(x, y, z)`. In the context
`z, y, x` the variables are `x = 2`, `y = 1`, `z = 0`. -/
def exampleFormula (R : Rel 3) : Formula Rel 0 := .all (.ex (.all (.rel R ![2, 1, 0])))

/-- **Badiou's example, evaluated**: `(∀x)(∃y)(∀z) ℜ(x, y, z)` has the value
`Π_a (Ea ⇒ Σ_b (Ea ∩ Eb ∩ Π_c (Ec ⇒ ℜ(a, b, c))))`. -/
theorem eval_example (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) (R : Rel 3) :
    W.eval I (exampleFormula R) Fin.elim0 =
      ⨅ a, (W.E a ⇨ ⨆ b, (W.E a ⊓ W.E b ⊓ ⨅ c, (W.E c ⇨ W.relVal I R ![a, b, c]))) := by
  have hvec : ∀ a b c : A, (fun i => (Fin.cons c (Fin.cons b (Fin.cons a Fin.elim0 : Fin 1 → A) :
      Fin 2 → A) : Fin 3 → A) (![2, 1, 0] i)) = ![a, b, c] := by
    intro a b c
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · rfl
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨l, rfl⟩
    · rfl
    exact l.elim0
  have hrel : ∀ a b c : A, W.relVal I R ![a, b, c] ≤ W.E c ⊓ (W.E a ⊓ W.E b) := by
    intro a b c
    have h := W.relVal_le I R ![a, b, c]
    exact le_inf (h.trans (W.Etuple_le _ 2))
      (le_inf (h.trans (W.Etuple_le _ 0)) (h.trans (W.Etuple_le _ 1)))
  simp only [exampleFormula, eval, Etuple_cons, Etuple_elim0, hvec, top_inf_eq]
  refine iInf_congr fun a => congrArg (W.E a ⇨ ·) (iSup_congr fun b => ?_)
  rw [inf_top_eq, inf_comm (W.E b)]
  congr 1
  exact iInf_congr fun c => by rw [inf_eq_left.mpr (hrel a b c)]

/-! ## Badiou's clauses read literally -/

/-- **Badiou's clauses read literally** (pp. 176–181): the same operations,
with no existence written in: `ℜ(t(w))`, conjunction, union, dependence,
reverse, envelope and counter-envelope. -/
noncomputable def evalLiteral (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) :
    ∀ {n : ℕ}, Formula Rel n → (Fin n → A) → T
  | _, .rel R t, w => W.relVal I R (fun i => w (t i))
  | _, .and φ ψ, w => evalLiteral I φ w ⊓ evalLiteral I ψ w
  | _, .or φ ψ, w => evalLiteral I φ w ⊔ evalLiteral I ψ w
  | _, .imp φ ψ, w => evalLiteral I φ w ⇨ evalLiteral I ψ w
  | _, .not φ, w => (evalLiteral I φ w)ᶜ
  | _, .ex φ, w => ⨆ a, evalLiteral I φ (Fin.cons a w)
  | _, .all φ, w => ⨅ a, evalLiteral I φ (Fin.cons a w)

/-- "Everything exists": `∀x R(x)`, for `R` interpreted as the whole object. -/
def everythingExists (R : Rel 1) : Formula Rel 0 := .all (.rel R ![0])

/-- "Something does not exist": `∃x ¬R(x)`, for `R` interpreted as the whole
object. -/
def somethingInexists (R : Rel 1) : Formula Rel 0 := .ex (.not (.rel R ![0]))

section Existence

variable (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) (R : Rel 1)
  (hR : I 1 R = ⊤)

include hR in
/-- Interpreted as the whole object, `R(a)` has the value `Ea`: it says "`a`
exists". -/
theorem relVal_of_top (v : Fin 1 → A) : W.relVal I R v = W.E (v 0) := by
  rw [relVal, hR, chiMap_top, TruthMap.top_val]
  exact iInf_unique _

include hR in
/-- **In the topos, "everything exists" is absolutely true.** -/
theorem eval_everythingExists : W.eval I (everythingExists R) Fin.elim0 = ⊤ := by
  simp only [everythingExists, eval, Etuple_elim0, Etuple_cons, W.relVal_of_top I R hR,
    Matrix.cons_val_zero, Fin.cons_zero, inf_top_eq, inf_idem, himp_self, iInf_top]

include hR in
/-- **In the topos, "something does not exist" is absolutely false.** -/
theorem eval_somethingInexists : W.eval I (somethingInexists R) Fin.elim0 = ⊥ := by
  simp only [somethingInexists, eval, Etuple_cons, Etuple_elim0, W.relVal_of_top I R hR,
    Matrix.cons_val_zero, Fin.cons_zero, inf_top_eq, inf_idem, compl_inf_self, iSup_bot]

include hR in
/-- **Read literally, "everything exists" is absolutely false**, in every
object: the inexistent is a counterexample. -/
theorem evalLiteral_everythingExists (hM : W.Materialist) :
    W.evalLiteral I (everythingExists R) Fin.elim0 = ⊥ := by
  simp only [everythingExists, evalLiteral, W.relVal_of_top I R hR, Matrix.cons_val_zero,
    Fin.cons_zero]
  obtain ⟨z, hz⟩ := W.exists_inexistent hM
  exact le_bot_iff.mp ((iInf_le _ z).trans hz.le)

include hR in
/-- **Read literally, "something does not exist" is absolutely true**, in
every object: the inexistent is a witness. -/
theorem evalLiteral_somethingInexists (hM : W.Materialist) :
    W.evalLiteral I (somethingInexists R) Fin.elim0 = ⊤ := by
  simp only [somethingInexists, evalLiteral, W.relVal_of_top I R hR, Matrix.cons_val_zero,
    Fin.cons_zero]
  obtain ⟨z, hz⟩ := W.exists_inexistent hM
  exact eq_top_iff.mpr (le_iSup_of_le z (by rw [hz, compl_bot]))

end Existence

end Appearing

end LogicsOfWorlds
