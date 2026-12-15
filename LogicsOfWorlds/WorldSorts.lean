import LogicsOfWorlds.WorldFormulas

/-!
# Formulas over several objects: relations between different objects

`WorldFormulas.lean` builds the first-order logic of one object: every
variable ranges over the same object. A world has many objects, and
Badiou's relations are often between different ones. This file builds the
many-sorted logic of a world: each variable has a sort, each sort names an
object, and relation symbols relate elements of different objects.

* `ctxSheaf G Γ`: for a context `Γ` of sorts, the product `Π_i G(Γ i)` of
  the objects it names, proved to be the categorical product
  (`ctxSheafIsLimit`).
* `Formula Rel Γ`: formulas whose free variables have the sorts `Γ`; each
  quantifier binds a variable of a given sort.
* `sem`: the meaning of a formula in the topos, a subobject of the product,
  built only from the topos (pullback, the operations on subobjects, image
  and universal quantification along the projections).
* `chiMap_sem_val`: its truth value is given by Kripke–Joyal forcing.
* For a family of objects under the postulate of materialism, the forcing
  value at a tuple of elements is Badiou's protocol with existence written
  in (`force_eltTuple`, `sentence_val`), as for one object, with each
  quantifier ranging over the elements of its own object.
* Atomic formulas apply a relation symbol to any variables of the right
  sorts (`Formula.rel R t h`: the proof `h` checks the sorts), so one symbol
  can be used at several places of a formula.
* Example (`eval_totality`): for a relation `ℜ` between two objects `A` and
  `B`, "every `x` in `A` is related to some `y` in `B`" has the value
  `Π_a (Ea ⇒ Σ_b ℜ(a, b))`. `WorldRelations.lean` uses this sentence to show
  that Badiou's relations between objects are the functional relations of the
  world's logic.
-/

universe u

open CategoryTheory Opposite Limits

namespace LogicsOfWorlds

variable {T : Type u} [Order.Frame T]

namespace FrameSheaf

/-- Dependent tuples of sections: the elementary sheaf `Π_i S_i`. -/
def piDep {κ : Type} (S : κ → FrameSheaf T) : FrameSheaf T where
  F p := ∀ i, (S i).F p
  res h v := fun i => (S i).res h (v i)
  res_refl v := funext fun i => (S i).res_refl (v i)
  res_res hqp hrq v := funext fun i => (S i).res_res hqp hrq (v i)
  ext r hr hsup v v' h :=
    funext fun i => (S i).ext r hr hsup (v i) (v' i) fun j => congrFun (h j) i
  glue r s hs := by
    have key : ∀ i : κ, ∃ g : (S i).F (⨆ j, r j), ∀ j, (S i).res (le_iSup r j) g = s j i :=
      fun i => (S i).glue r (fun j => s j i) fun j k => congrFun (hs j k) i
    choose g hg using key
    exact ⟨g, fun j => funext fun i => hg i j⟩

end FrameSheaf

namespace Sorted

variable {S : Type}

/-- The product `Π_i G(Γ i)` of the objects that a context of sorts names. -/
def ctxSheaf (G : S → Sheaf (frameTopology T) (Type u)) {n : ℕ} (Γ : Fin n → S) :
    Sheaf (frameTopology T) (Type u) :=
  (FrameSheaf.piDep fun i => FrameSheaf.ofSheaf (G (Γ i))).toSheaf

section Tuples

variable {G : S → Sheaf (frameTopology T) (Type u)} {n : ℕ} {Γ : Fin n → S}

/-- A tuple of sections over `p`, as a section of the product. -/
def tup {p : T} (v : ∀ i, (G (Γ i)).obj.obj (op p)) : (ctxSheaf G Γ).obj.obj (op p) := v

/-- The components of a section of the product. -/
def untup {p : T} (x : (ctxSheaf G Γ).obj.obj (op p)) : ∀ i, (G (Γ i)).obj.obj (op p) := x

/-- Restriction of a tuple, component by component. -/
def resTuple {p r : T} (h : r ≤ p) (v : ∀ i, (G (Γ i)).obj.obj (op p)) :
    ∀ i, (G (Γ i)).obj.obj (op r) :=
  fun i => (G (Γ i)).obj.map (homOfLE h).op (v i)

theorem ctxSheaf_map_tup {p r : T} (h : r ≤ p) (v : ∀ i, (G (Γ i)).obj.obj (op p)) :
    (ctxSheaf G Γ).obj.map (homOfLE h).op (tup v) = tup (resTuple h v) := rfl

variable (G) in
/-- Moving a section along an equality of sorts. -/
def castSec {s s' : S} (e : s = s') {X : Tᵒᵖ} (x : (G s).obj.obj X) : (G s').obj.obj X :=
  e ▸ x

theorem castSec_map {s s' : S} (e : s = s') {X Y : Tᵒᵖ} (f : X ⟶ Y) (x : (G s).obj.obj X) :
    (G s').obj.map f (castSec G e x) = castSec G e ((G s).obj.map f x) := by
  subst e
  rfl

variable (G) in
/-- **Substitution of variables** along `t : Fin m → Fin n`, from the product
over `Γ` to the product over `Δ`, when the sorts match: `Γ (t i) = Δ i`. -/
def substMap {m : ℕ} {Δ : Fin m → S} (t : Fin m → Fin n) (h : ∀ i, Γ (t i) = Δ i) :
    ctxSheaf G Γ ⟶ ctxSheaf G Δ :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun x => tup fun i => castSec G (h i) (untup x (t i))
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x =>
        funext fun i => (castSec_map (G := G) (h i) _ (untup x (t i))).symm }

variable (G) in
/-- Forgetting the variable bound by the innermost quantifier, of sort `s`. -/
def tailMap (s : S) : ctxSheaf G (Fin.cons s Γ : Fin (n + 1) → S) ⟶ ctxSheaf G Γ :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun x => tup fun i => untup x i.succ
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }

variable (G) in
/-- The projection to the `i`-th object. -/
def projMap (i : Fin n) : ctxSheaf G Γ ⟶ G (Γ i) :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun x => untup x i
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }

variable (G Γ) in
/-- **The product of the objects of a context** in the category of sheaves,
with the projections `projMap`. -/
def ctxSheafIsLimit : IsLimit (Fan.mk (ctxSheaf G Γ) (projMap G (Γ := Γ))) :=
  Fan.IsLimit.mk _
    (fun s => ObjectProperty.homMk
      { app := fun p => ↾fun x => tup fun i => (s.proj i).hom.app p x
        naturality := fun p q f => ConcreteCategory.hom_ext _ _ fun x => by
          change (fun i => (s.proj i).hom.app q (s.pt.obj.map f x)) =
            fun i => (G (Γ i)).obj.map (homOfLE (leOfHom f.unop)).op ((s.proj i).hom.app p x)
          funext i
          rw [NatTrans.naturality_apply]
          rfl })
    (fun _ _ => rfl)
    (fun s m hm => Sheaf.hom_ext (NatTrans.ext (funext fun p =>
      ConcreteCategory.hom_ext _ _ fun x => by
        change untup (m.hom.app p x) = fun i => (s.proj i).hom.app p x
        funext i
        exact congrArg (fun φ => φ.hom.app p x) (hm i))))

/-- A section of the product over `s, Γ` that lies over a restriction of `v`
is a section `a` of sort `s` followed by that restriction. -/
theorem eq_cons_of_tail {s : S} {p r : T} {h : r ≤ p} {v : ∀ i, (G (Γ i)).obj.obj (op p)}
    {x : (ctxSheaf G (Fin.cons s Γ : Fin (n + 1) → S)).obj.obj (op r)}
    (hx : (tailMap G s).hom.app (op r) x = (ctxSheaf G Γ).obj.map (homOfLE h).op (tup v)) :
    x = tup (Fin.cons (untup x 0) (resTuple h v) :
      ∀ i, (G ((Fin.cons s Γ : Fin (n + 1) → S) i)).obj.obj (op r)) := by
  have ht : (fun i : Fin n => untup x i.succ) = resTuple h v := hx
  refine (Fin.cons_self_tail (untup x)).symm.trans ?_
  exact congrArg (fun q => (Fin.cons (untup x 0) q :
    ∀ i, (G ((Fin.cons s Γ : Fin (n + 1) → S) i)).obj.obj (op r))) ht

theorem tail_cons {s : S} {p r : T} (a : (G s).obj.obj (op r)) (h : r ≤ p)
    (v : ∀ i, (G (Γ i)).obj.obj (op p)) :
    (tailMap G s).hom.app (op r)
        (tup (Fin.cons a (resTuple h v) :
          ∀ i, (G ((Fin.cons s Γ : Fin (n + 1) → S) i)).obj.obj (op r))) =
      (ctxSheaf G Γ).obj.map (homOfLE h).op (tup v) := rfl

end Tuples

/-! ## Many-sorted formulas -/

/-- Formulas whose free variables have the sorts `Γ`, over relation symbols
`Rel m Δ` of each arity `Δ : Fin m → S` (the sorts of the arguments).
Variables are de Bruijn indices, and a quantifier binds a variable of a given
sort. An atomic formula `rel R t h` is `R(x_{t 0}, …, x_{t (m-1)})`, where
`h` checks that each argument has the sort the symbol asks for. -/
inductive Formula (Rel : ∀ m, (Fin m → S) → Type) : ∀ {n : ℕ}, (Fin n → S) → Type
  | rel {n m : ℕ} {Γ : Fin n → S} {Δ : Fin m → S} (R : Rel m Δ) (t : Fin m → Fin n)
      (h : ∀ i, Γ (t i) = Δ i) : Formula Rel Γ
  | and {n : ℕ} {Γ : Fin n → S} (φ ψ : Formula Rel Γ) : Formula Rel Γ
  | or {n : ℕ} {Γ : Fin n → S} (φ ψ : Formula Rel Γ) : Formula Rel Γ
  | imp {n : ℕ} {Γ : Fin n → S} (φ ψ : Formula Rel Γ) : Formula Rel Γ
  | not {n : ℕ} {Γ : Fin n → S} (φ : Formula Rel Γ) : Formula Rel Γ
  | ex {n : ℕ} {Γ : Fin n → S} (s : S) (φ : Formula Rel (Fin.cons s Γ : Fin (n + 1) → S)) :
      Formula Rel Γ
  | all {n : ℕ} {Γ : Fin n → S} (s : S) (φ : Formula Rel (Fin.cons s Γ : Fin (n + 1) → S)) :
      Formula Rel Γ

variable {Rel : ∀ m, (Fin m → S) → Type} {G : S → Sheaf (frameTopology T) (Type u)}

/-- **The meaning of a formula in the topos**: a subobject of the product of
the objects its free variables range over. -/
noncomputable def sem (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf G Δ)) :
    ∀ {n : ℕ} {Γ : Fin n → S}, Formula Rel Γ → Subobject (ctxSheaf G Γ)
  | _, _, .rel R t h => (Subobject.pullback (substMap G t h)).obj (I _ _ R)
  | _, _, .and φ ψ => sem I φ ⊓ sem I ψ
  | _, _, .or φ ψ => sem I φ ⊔ sem I ψ
  | _, _, .imp φ ψ => subobjectHImp (sem I φ) (sem I ψ)
  | _, _, .not φ => subobjectCompl (sem I φ)
  | _, _, .ex s φ => (Subobject.exists (tailMap G s)).obj (sem I φ)
  | _, _, .all s φ => subobjectForall (tailMap G s) (sem I φ)

/-- **Forcing values**, clause by clause. -/
noncomputable def force (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf G Δ)) :
    ∀ {n : ℕ} {Γ : Fin n → S}, Formula Rel Γ → ∀ {p : T}, (∀ i, (G (Γ i)).obj.obj (op p)) → T
  | _, _, .rel R t h, _, v => (chiMap (I _ _ R)).val (tup fun i => castSec G (h i) (v (t i)))
  | _, _, .and φ ψ, _, v => force I φ v ⊓ force I ψ v
  | _, _, .or φ ψ, _, v => force I φ v ⊔ force I ψ v
  | _, _, .imp φ ψ, p, v => (force I φ v ⇨ force I ψ v) ⊓ p
  | _, _, .not φ, p, v => (force I φ v)ᶜ ⊓ p
  | _, Γ, .ex s φ, p, v => ⨆ (r : T) (h : r ≤ p) (a : (G s).obj.obj (op r)),
      force I φ (Fin.cons a (resTuple h v) :
        ∀ i, (G ((Fin.cons s Γ : Fin (_ + 1) → S) i)).obj.obj (op r))
  | _, Γ, .all s φ, p, v => p ⊓ ⨅ (q : T) (h : q ≤ p) (a : (G s).obj.obj (op q)),
      (q ⇨ force I φ (Fin.cons a (resTuple h v) :
        ∀ i, (G ((Fin.cons s Γ : Fin (_ + 1) → S) i)).obj.obj (op q)))

/-- **The topos meaning of a formula is computed by forcing.** -/
theorem chiMap_sem_val (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf G Δ))
    {n : ℕ} {Γ : Fin n → S} (φ : Formula Rel Γ) :
    ∀ {p : T} (v : ∀ i, (G (Γ i)).obj.obj (op p)),
      (chiMap (sem I φ)).val (tup v) = force I φ v := by
  induction φ with
  | rel R t h =>
    intro p v
    change (chiMap ((Subobject.pullback (substMap G t h)).obj (I _ _ R))).val (tup v) = _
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
  | @ex n Γ s φ ih =>
    intro p v
    change (chiMap ((Subobject.exists (tailMap G s)).obj (sem I φ))).val (tup v) =
      ⨆ (r : T) (h : r ≤ p) (a : (G s).obj.obj (op r)),
        force I φ (Fin.cons a (resTuple h v) :
          ∀ i, (G ((Fin.cons s Γ : Fin (n + 1) → S) i)).obj.obj (op r))
    rw [chiMap_exists, TruthMap.existsMap_val]
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨r, h, x, hx, rfl⟩
      rw [eq_cons_of_tail hx, ih]
      exact le_iSup_of_le r (le_iSup_of_le h (le_iSup_of_le (untup x 0) le_rfl))
    · refine iSup_le fun r => iSup_le fun h => iSup_le fun a => ?_
      rw [← ih]
      exact TruthMap.le_existsVal _ _ h (tup v) _ (tail_cons a h v)
  | @all n Γ s φ ih =>
    intro p v
    change (chiMap (subobjectForall (tailMap G s) (sem I φ))).val (tup v) =
      p ⊓ ⨅ (q : T) (h : q ≤ p) (a : (G s).obj.obj (op q)),
        (q ⇨ force I φ (Fin.cons a (resTuple h v) :
          ∀ i, (G ((Fin.cons s Γ : Fin (n + 1) → S) i)).obj.obj (op q)))
    rw [chiMap_subobjectForall, TruthMap.forallMap_val, TruthMap.forallVal]
    congr 1
    apply le_antisymm
    · refine le_iInf fun q => le_iInf fun h => le_iInf fun a => sInf_le ?_
      exact ⟨q, h, _, tail_cons a h v, by rw [ih]⟩
    · refine le_sInf ?_
      rintro _ ⟨q, h, x, hx, rfl⟩
      rw [eq_cons_of_tail hx, ih]
      exact iInf_le_of_le q (iInf_le_of_le h (iInf_le_of_le (untup x 0) le_rfl))

/-! ## The protocol on the elements of several objects -/

section Objects

variable {A : S → Type u} (W : ∀ s, Appearing T (A s))

/-- The sheaves of atoms of a family of objects. -/
abbrev atomSheaves : S → Sheaf (frameTopology T) (Type u) := fun s => (W s).atomSheaf

/-- The existence of a tuple of elements of several objects. -/
def Etuple {n : ℕ} {Γ : Fin n → S} (w : ∀ i, A (Γ i)) : T := ⨅ i, (W (Γ i)).E (w i)

theorem Etuple_le {n : ℕ} {Γ : Fin n → S} (w : ∀ i, A (Γ i)) (i : Fin n) :
    Etuple W w ≤ (W (Γ i)).E (w i) :=
  iInf_le (fun i => (W (Γ i)).E (w i)) i

theorem Etuple_zero {Γ : Fin 0 → S} (w : ∀ i, A (Γ i)) : Etuple W w = ⊤ :=
  iInf_of_empty _

theorem Etuple_cons {n : ℕ} {Γ : Fin n → S} (s : S) (a : A s) (w : ∀ i, A (Γ i)) :
    Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) =
      (W s).E a ⊓ Etuple W w := by
  apply le_antisymm
  · exact le_inf (Etuple_le W _ 0) (le_iInf fun i => Etuple_le W _ i.succ)
  · refine le_iInf fun i => ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact inf_le_left
    · exact inf_le_right.trans (Etuple_le W w j)

/-- The section of the product that a tuple of elements gives: their atoms,
localized to the existence of the tuple. -/
def eltTuple {n : ℕ} {Γ : Fin n → S} (w : ∀ i, A (Γ i)) :
    ∀ i, ((W (Γ i)).atomSheaf).obj.obj (op (Etuple W w)) :=
  fun i => ⟨Appearing.res ((W (Γ i)).atomOf (w i)) (Etuple W w),
    (W (Γ i)).res_mem ((W (Γ i)).atomOf_mem_Sec (w i)) (Etuple_le W w i)⟩

/-- Moving an element along an equality of sorts. -/
def castElt {s s' : S} (e : s = s') (a : A s) : A s' := e ▸ a

theorem E_castElt {s s' : S} (e : s = s') (a : A s) : (W s').E (castElt e a) = (W s).E a := by
  subst e
  rfl

/-- Moving the localized atom of an element along an equality of sorts. -/
theorem castSec_val {s s' : S} (e : s = s') {X : Tᵒᵖ} (x : ((W s).atomSheaf).obj.obj X)
    (a : A s) (q : T) (hx : x.val = Appearing.res ((W s).atomOf a) q) :
    (castSec (atomSheaves W) e x).val = Appearing.res ((W s').atomOf (castElt e a)) q := by
  subst e
  exact hx

/-- The arguments of an atomic formula: the tuple `w` substituted along `t`,
each element moved to the sort the symbol asks for. -/
def substElt {n m : ℕ} {Γ : Fin n → S} {Δ : Fin m → S} (t : Fin m → Fin n)
    (h : ∀ i, Γ (t i) = Δ i) (w : ∀ i, A (Γ i)) : ∀ i, A (Δ i) :=
  fun i => castElt (h i) (w (t i))

/-- The degree to which a relation symbol holds of a tuple of elements:
Badiou's `ℜ(a, b, …)`, for elements of different objects. -/
noncomputable def relVal
    (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf (atomSheaves W) Δ))
    {m : ℕ} {Δ : Fin m → S} (R : Rel m Δ) (w : ∀ i, A (Δ i)) : T :=
  (chiMap (I m Δ R)).val (tup (eltTuple W w))

/-- **The protocol of evaluation**, over several objects: Badiou's operations
with the existence of the tuple written in, each quantifier ranging over the
elements of its own object. -/
noncomputable def eval
    (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf (atomSheaves W) Δ)) :
    ∀ {n : ℕ} {Γ : Fin n → S}, Formula Rel Γ → (∀ i, A (Γ i)) → T
  | _, _, .rel R t h, w => relVal W I R (substElt t h w) ⊓ Etuple W w
  | _, _, .and φ ψ, w => eval I φ w ⊓ eval I ψ w
  | _, _, .or φ ψ, w => eval I φ w ⊔ eval I ψ w
  | _, _, .imp φ ψ, w => (eval I φ w ⇨ eval I ψ w) ⊓ Etuple W w
  | _, _, .not φ, w => (eval I φ w)ᶜ ⊓ Etuple W w
  | _, Γ, .ex s φ, w =>
      ⨆ a : A s, eval I φ (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (_ + 1) → S) i))
  | _, Γ, .all s φ, w => Etuple W w ⊓
      ⨅ a : A s, ((W s).E a ⇨
        eval I φ (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (_ + 1) → S) i)))

/-- A truth map on the product takes the same value at two tuples of atoms
over the same degree. -/
theorem tupleVal_congr {n : ℕ} {Γ : Fin n → S} (ψ : TruthMap (ctxSheaf (atomSheaves W) Γ))
    {p p' : T} (hp : p = p') (x : ∀ i, ((W (Γ i)).atomSheaf).obj.obj (op p))
    (x' : ∀ i, ((W (Γ i)).atomSheaf).obj.obj (op p')) (h : ∀ i, (x i).val = (x' i).val) :
    ψ.val (tup (G := atomSheaves W) x) = ψ.val (tup (G := atomSheaves W) x') := by
  subst hp
  rw [show x = x' from funext fun i => Subtype.ext (h i)]

/-- Joining an element `a` of sort `s` to the tuple `w`, as sections. -/
theorem force_cons_eq
    (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf (atomSheaves W) Δ))
    {n : ℕ} {Γ : Fin n → S} {s : S} (φ : Formula Rel (Fin.cons s Γ : Fin (n + 1) → S))
    (a : A s) (w : ∀ i, A (Γ i)) {r : T} (h : r ≤ Etuple W w)
    (hr : r = Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)))
    (b : ((W s).atomSheaf).obj.obj (op r)) (hb : b.val = Appearing.res ((W s).atomOf a) r) :
    force I φ (Fin.cons b (resTuple h (eltTuple W w)) :
        ∀ i, ((atomSheaves W) ((Fin.cons s Γ : Fin (n + 1) → S) i)).obj.obj (op r)) =
      force I φ (eltTuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i))) := by
  rw [← chiMap_sem_val, ← chiMap_sem_val]
  refine tupleVal_congr W _ hr _ _ fun i => ?_
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · change b.val = Appearing.res ((W s).atomOf a)
      (Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)))
    rw [hb, ← hr]
  · change Appearing.res (Appearing.res ((W (Γ j)).atomOf (w j)) (Etuple W w)) r =
      Appearing.res ((W (Γ j)).atomOf (w j))
        (Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)))
    rw [Appearing.res_res, inf_eq_right.mpr h, ← hr]

/-- Under the postulate, each section is the section of an element. -/
theorem exists_eltSection {s : S} (hM : (W s).Materialist) {r : T}
    (x : ((W s).atomSheaf).obj.obj (op r)) :
    ∃ a, r = (W s).E a ∧ x.val = (W s).atomOf a :=
  (W s).exists_eltSection hM x

/-- **The protocol computes the topos values**, for formulas over several
objects that all obey the postulate of materialism. -/
theorem force_eltTuple (hM : ∀ s, (W s).Materialist)
    (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf (atomSheaves W) Δ))
    {n : ℕ} {Γ : Fin n → S} (φ : Formula Rel Γ) :
    ∀ w : ∀ i, A (Γ i), force I φ (eltTuple W w) = eval W I φ w := by
  induction φ with
  | @rel n m Γ Δ R t h =>
    intro w
    change (chiMap (I _ _ R)).val
        (tup fun i => castSec (atomSheaves W) (h i) (eltTuple W w (t i))) =
      (chiMap (I _ _ R)).val (tup (eltTuple W (substElt t h w))) ⊓ Etuple W w
    have hle : Etuple W w ≤ Etuple W (substElt t h w) :=
      le_iInf fun i => (Etuple_le W w (t i)).trans_eq (E_castElt W (h i) (w (t i))).symm
    rw [← TruthMap.val_res _ hle, ctxSheaf_map_tup]
    refine tupleVal_congr W _ rfl _ _ fun i => ?_
    rw [castSec_val W (h i) _ (w (t i)) (Etuple W w) rfl]
    change Appearing.res ((W (Δ i)).atomOf (castElt (h i) (w (t i)))) (Etuple W w) =
      Appearing.res (Appearing.res ((W (Δ i)).atomOf (castElt (h i) (w (t i))))
        (Etuple W (substElt t h w))) (Etuple W w)
    rw [Appearing.res_res, inf_eq_right.mpr hle]
  | and φ ψ ihφ ihψ =>
    intro w
    change force I φ _ ⊓ force I ψ _ = eval W I φ w ⊓ eval W I ψ w
    rw [ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    intro w
    change force I φ _ ⊔ force I ψ _ = eval W I φ w ⊔ eval W I ψ w
    rw [ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    intro w
    change (force I φ _ ⇨ force I ψ _) ⊓ _ = (eval W I φ w ⇨ eval W I ψ w) ⊓ Etuple W w
    rw [ihφ, ihψ]
  | not φ ih =>
    intro w
    change (force I φ _)ᶜ ⊓ _ = (eval W I φ w)ᶜ ⊓ Etuple W w
    rw [ih]
  | @ex n Γ s φ ih =>
    intro w
    change (⨆ (r : T) (h : r ≤ Etuple W w) (b : ((W s).atomSheaf).obj.obj (op r)),
        force I φ (Fin.cons b (resTuple h (eltTuple W w)) :
          ∀ i, ((atomSheaves W) ((Fin.cons s Γ : Fin (n + 1) → S) i)).obj.obj (op r))) =
      ⨆ a : A s, eval W I φ (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i))
    apply le_antisymm
    · refine iSup_le fun r => iSup_le fun h => iSup_le fun b => ?_
      obtain ⟨a, hra, hba⟩ := exists_eltSection W (hM s) b
      have hr : r = Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) := by
        rw [Etuple_cons, ← hra, inf_eq_left.mpr h]
      have hb : b.val = Appearing.res ((W s).atomOf a) r := by
        rw [hba, hra, (W s).res_self ((W s).atomOf_mem_Sec a)]
      rw [force_cons_eq W I φ a w h hr b hb, ih]
      exact le_iSup_of_le a le_rfl
    · refine iSup_le fun a => ?_
      have hc := Etuple_cons W s a w
      have h : Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) ≤
          Etuple W w := hc.le.trans inf_le_right
      have hEa : Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) ≤
          (W s).E a := hc.le.trans inf_le_left
      let b : ((W s).atomSheaf).obj.obj
          (op (Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)))) :=
        ⟨Appearing.res ((W s).atomOf a) _, (W s).res_mem ((W s).atomOf_mem_Sec a) hEa⟩
      rw [← ih, ← force_cons_eq W I φ a w h rfl b rfl]
      exact le_iSup_of_le _ (le_iSup_of_le h (le_iSup_of_le b le_rfl))
  | @all n Γ s φ ih =>
    intro w
    change Etuple W w ⊓ (⨅ (q : T) (h : q ≤ Etuple W w) (b : ((W s).atomSheaf).obj.obj (op q)),
        (q ⇨ force I φ (Fin.cons b (resTuple h (eltTuple W w)) :
          ∀ i, ((atomSheaves W) ((Fin.cons s Γ : Fin (n + 1) → S) i)).obj.obj (op q)))) =
      Etuple W w ⊓ ⨅ a : A s, ((W s).E a ⇨
        eval W I φ (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)))
    apply le_antisymm
    · refine le_inf inf_le_left (le_iInf fun a => ?_)
      have hr := Etuple_cons W s a w
      have h : Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) ≤
          Etuple W w := hr.le.trans inf_le_right
      have hEa : Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) ≤
          (W s).E a := hr.le.trans inf_le_left
      let b : ((W s).atomSheaf).obj.obj
          (op (Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)))) :=
        ⟨Appearing.res ((W s).atomOf a) _, (W s).res_mem ((W s).atomOf_mem_Sec a) hEa⟩
      have key := force_cons_eq W I φ a w h rfl b rfl
      rw [ih] at key
      rw [le_himp_iff]
      calc (Etuple W w ⊓ ⨅ (q : T) (h : q ≤ Etuple W w)
              (b : ((W s).atomSheaf).obj.obj (op q)),
              (q ⇨ force I φ (Fin.cons b (resTuple h (eltTuple W w)) :
                ∀ i, ((atomSheaves W) ((Fin.cons s Γ : Fin (n + 1) → S) i)).obj.obj (op q))))
            ⊓ (W s).E a
          ≤ Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) ⊓
              (Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) ⇨
                eval W I φ (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i))) := by
            refine le_inf ?_ ?_
            · rw [hr]
              exact le_inf inf_le_right (inf_le_left.trans inf_le_left)
            · refine inf_le_left.trans (inf_le_right.trans ?_)
              rw [← key]
              exact iInf_le_of_le _ (iInf_le_of_le h (iInf_le_of_le b le_rfl))
        _ ≤ eval W I φ (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) :=
            inf_himp_le
    · refine le_inf inf_le_left (le_iInf fun q => le_iInf fun h => le_iInf fun b => ?_)
      obtain ⟨a, hqa, hba⟩ := exists_eltSection W (hM s) b
      have hr : q = Etuple W (Fin.cons a w : ∀ i, A ((Fin.cons s Γ : Fin (n + 1) → S) i)) := by
        rw [Etuple_cons, ← hqa, inf_eq_left.mpr h]
      have hb : b.val = Appearing.res ((W s).atomOf a) q := by
        rw [hba, hqa, (W s).res_self ((W s).atomOf_mem_Sec a)]
      rw [force_cons_eq W I φ a w h hr b hb, ih, hqa]
      exact inf_le_right.trans (iInf_le _ a)

/-- **The value of a sentence over several objects** is the protocol at the
empty tuple. -/
theorem sentence_val (hM : ∀ s, (W s).Materialist)
    (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf (atomSheaves W) Δ))
    {Γ : Fin 0 → S} (φ : Formula Rel Γ) (w : ∀ i, A (Γ i)) :
    (chiMap (sem I φ)).val (tup (eltTuple W w)) = eval W I φ w :=
  (chiMap_sem_val I φ _).trans (force_eltTuple W hM I φ w)

theorem relVal_le
    (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf (atomSheaves W) Δ))
    {m : ℕ} {Δ : Fin m → S} (R : Rel m Δ) (w : ∀ i, A (Δ i)) :
    relVal W I R w ≤ Etuple W w :=
  TruthMap.val_le _ _

/-! ## Totality: a relation between two objects -/

/-- The pair `(a, b)` of an element of `A s₁` and an element of `A s₂`. -/
def pair {s₁ s₂ : S} (a : A s₁) (b : A s₂) : ∀ i, A (![s₁, s₂] i) :=
  Fin.cons a (Fin.cons b (fun i => i.elim0) : ∀ i : Fin 1, A (![s₁, s₂] i.succ))

/-- "Every `x` of sort `s₁` is related by `ℜ` to some `y` of sort `s₂`":
`(∀x : s₁)(∃y : s₂) ℜ(x, y)`. In the context `y, x` the variables are
`x = 1` and `y = 0`, so the arguments of `ℜ` are `![1, 0]`. -/
def totality {s₁ s₂ : S} (R : Rel 2 ![s₁, s₂]) : Formula Rel (![] : Fin 0 → S) :=
  .all s₁ (.ex s₂ (.rel R ![1, 0] (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))

/-- **Totality, evaluated**: "every `x` in `A` is related to some `y` in `B`"
has the value `Π_a (Ea ⇒ Σ_b ℜ(a, b))`. -/
theorem eval_totality
    (I : ∀ m (Δ : Fin m → S), Rel m Δ → Subobject (ctxSheaf (atomSheaves W) Δ))
    {s₁ s₂ : S} (R : Rel 2 ![s₁, s₂]) (w : ∀ i, A ((![] : Fin 0 → S) i)) :
    eval W I (totality R) w =
      ⨅ a : A s₁, ((W s₁).E a ⇨ ⨆ b : A s₂, relVal W I R (pair a b)) := by
  have hle : ∀ (a : A s₁) (b : A s₂),
      relVal W I R (pair a b) ≤ (W s₂).E b ⊓ ((W s₁).E a ⊓ ⊤) := fun a b => by
    have h := relVal_le W I R (pair a b)
    have h0 : relVal W I R (pair a b) ≤ (W s₁).E a := h.trans (Etuple_le W (pair a b) 0)
    have h1 : relVal W I R (pair a b) ≤ (W s₂).E b := h.trans (Etuple_le W (pair a b) 1)
    exact le_inf h1 (le_inf h0 le_top)
  rw [totality, eval, Etuple_zero, top_inf_eq]
  refine iInf_congr fun a => congrArg ((W s₁).E a ⇨ ·) ?_
  rw [eval]
  refine iSup_congr fun b => ?_
  rw [eval, Etuple_cons, Etuple_cons, Etuple_zero]
  refine Eq.trans ?_ (inf_eq_left.mpr (hle a b))
  congr 2
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rfl
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · rfl
  exact k.elim0

end Objects

end Sorted

end LogicsOfWorlds
