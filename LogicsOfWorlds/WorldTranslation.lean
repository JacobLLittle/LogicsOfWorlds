import LogicsOfWorlds.WorldProtocol
import LogicsOfWorlds.WorldRelations
import Mathlib.Order.Hom.CompleteLattice

/-!
# What travels from one world to another

`BookI/Resurrection.lean` relates two worlds by a *translation of the rules of
appearing*: a frame homomorphism `g : T₂ → T₁` from one transcendental to
another. It carries every point of `T₁` to a point of `T₂` (`x ↦ x ∘ g`), and
shows that what survives of a *treatable* truth depends on the new logic
alone. Points travel along `g`. This file asks what happens to the *statements*
of the world, which travel the other way, as in every topos (an inverse image
sends the sheaves of `T₂` to sheaves of `T₁`).

## The translation of an object

An object `(A, Id)` of a world over `T₂` is read in a world over `T₁` as
`(A, g ∘ Id)`: the same elements, each identity degree read through `g`
(`Appearing.translate`). This is Fourman and Scott's description of the inverse
image of a locale map on `Ω`-sets. The translated object need not obey the
postulate of materialism (new atoms appear as soon as `T₁` has covers that `T₂`
lacks), and none is needed: by `WorldProtocol.lean` the protocol of evaluation
on the elements still computes the topos values, and by `IndexedTopos.lean` the
object is isomorphic to a materialist one. No theorem below assumes the postulate,
for the old object or for the new one.

## The theorem

For the first-order formulas of `WorldFormulas.lean`, a formula is

* **geometric** (`IsGeom`) when it is built from atomic formulas by "and",
  "or" and "there exists" (union, conjunction, envelope);
* **positive** (`IsPos`) when it is also allowed "for all", and "implies" and
  "not" applied to a *geometric* formula as hypothesis.

Then, with the relation symbols translated by `g` (`g ∘ ρ`):

1. **Geometric statements keep their value**, exactly: `evalR_translate_of_geom`,
   `‖φ‖' = g ‖φ‖`.
2. **Positive statements keep at least their value**:
   `le_evalR_translate_of_pos`, `g ‖φ‖ ≤ ‖φ‖'`. In particular a positive
   sentence that is absolutely true stays absolutely true
   (`sentence_carried_of_pos`), and a *dependence* between geometric statements
   (`φ ≤ ψ`, Badiou's `φ ⇒ ψ = M`, p. 171) is carried (`dependence_carried`).
3. **Nothing else is carried** (`WorldTranslationExamples`): the negation of a
   relation, a double negation, a dependence with a hypothesis that is not
   geometric, a universal statement over an infinite object. A truth can be lost.
4. **Exactly the complete Heyting homomorphisms keep everything**
   (`isCompleteHeyting_iff`): `g` preserves every formula, in every object of
   every world, iff it preserves implication and arbitrary meets. Out of a
   *Boolean* transcendental every frame homomorphism is such
   (`isCompleteHeyting_of_boolean`): a classical world loses nothing.
-/

universe u

open CategoryTheory Opposite Limits

namespace LogicsOfWorlds

section Algebra

variable {T₂ T₁ : Type u} [Order.Frame T₂] [Order.Frame T₁] {A : Type u}
variable {Rel : ℕ → Type}

namespace Appearing

/-- **The translation of an object along a frame homomorphism.** The same
elements, with the identity degrees read through `g`. -/
def translate (W : Appearing T₂ A) (g : FrameHom T₂ T₁) : Appearing T₁ A where
  Id a b := g (W.Id a b)
  symm a b := by rw [W.symm]
  trans a b c := by
    rw [← map_inf]
    exact OrderHomClass.monotone g (W.trans a b c)

@[simp] theorem translate_Id (W : Appearing T₂ A) (g : FrameHom T₂ T₁) (a b : A) :
    (W.translate g).Id a b = g (W.Id a b) := rfl

@[simp] theorem translate_E (W : Appearing T₂ A) (g : FrameHom T₂ T₁) (a : A) :
    (W.translate g).E a = g (W.E a) := rfl

/-- The existence of a tuple is translated as the existence of its components:
`g` preserves finite meets. -/
theorem translate_Etuple (W : Appearing T₂ A) (g : FrameHom T₂ T₁) :
    ∀ {n : ℕ} (w : Fin n → A), (W.translate g).Etuple w = g (W.Etuple w)
  | 0, w => by
    rw [show w = Fin.elim0 from Subsingleton.elim _ _, Etuple_elim0, Etuple_elim0, map_top]
  | n + 1, w => by
    rw [← Fin.cons_self_tail w, Etuple_cons, Etuple_cons, map_inf, translate_Etuple W g]
    rfl

/-- Translating along the identity changes nothing. -/
theorem translate_id (W : Appearing T₂ A) : W.translate (FrameHom.id T₂) = W := rfl

/-- Translation is functorial. -/
theorem translate_comp {T₃ : Type u} [Order.Frame T₃] (W : Appearing T₃ A)
    (f : FrameHom T₃ T₂) (g : FrameHom T₂ T₁) :
    (W.translate f).translate g = W.translate (g.comp f) := rfl

/-! ## The protocol with the relations given directly on the elements -/

/-- **Badiou's protocol of evaluation** (`Appearing.eval`), with the degree of
each relation symbol on each tuple of elements given directly by `ρ`, instead
of through a subobject. The existence `E(w)` of the tuple is written in. -/
noncomputable def evalR (W : Appearing T₂ A) (ρ : ∀ m, Rel m → (Fin m → A) → T₂) :
    ∀ {n : ℕ}, Formula Rel n → (Fin n → A) → T₂
  | _, .rel R t, w => ρ _ R (fun i => w (t i)) ⊓ W.Etuple w
  | _, .and φ ψ, w => evalR W ρ φ w ⊓ evalR W ρ ψ w
  | _, .or φ ψ, w => evalR W ρ φ w ⊔ evalR W ρ ψ w
  | _, .imp φ ψ, w => (evalR W ρ φ w ⇨ evalR W ρ ψ w) ⊓ W.Etuple w
  | _, .not φ, w => (evalR W ρ φ w)ᶜ ⊓ W.Etuple w
  | _, .ex φ, w => ⨆ a, evalR W ρ φ (Fin.cons a w)
  | _, .all φ, w => W.Etuple w ⊓ ⨅ a, (W.E a ⇨ evalR W ρ φ (Fin.cons a w))

end Appearing

namespace Formula

/-- **Geometric formulas**: atomic formulas, conjunction, disjunction and
existential quantification. In Badiou's vocabulary: the relation, the
conjunction, the union and the envelope. They say what there is and what
holds, never what fails or what holds of everything. -/
def IsGeom : ∀ {n : ℕ}, Formula Rel n → Prop
  | _, .rel _ _ => True
  | _, .and φ ψ => IsGeom φ ∧ IsGeom ψ
  | _, .or φ ψ => IsGeom φ ∧ IsGeom ψ
  | _, .imp _ _ => False
  | _, .not _ => False
  | _, .ex φ => IsGeom φ
  | _, .all _ => False

/-- **Positive formulas**: those built from atomic formulas by conjunction,
disjunction, "there exists" and "for all", together with "implies" and "not"
whose hypothesis is geometric. A geometric sequent `∀x̄ (φ ⇒ ψ)`, with `φ`
geometric and `ψ` positive, is positive. -/
def IsPos : ∀ {n : ℕ}, Formula Rel n → Prop
  | _, .rel _ _ => True
  | _, .and φ ψ => IsPos φ ∧ IsPos ψ
  | _, .or φ ψ => IsPos φ ∧ IsPos ψ
  | _, .imp φ ψ => IsGeom φ ∧ IsPos ψ
  | _, .not φ => IsGeom φ
  | _, .ex φ => IsPos φ
  | _, .all φ => IsPos φ

theorem IsGeom.isPos {n : ℕ} {φ : Formula Rel n} (h : φ.IsGeom) : φ.IsPos := by
  induction φ with
  | rel R t => trivial
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | imp φ ψ _ _ => exact h.elim
  | not φ _ => exact h.elim
  | ex φ ih => exact ih h
  | all φ _ => exact h.elim

end Formula

namespace Appearing

variable (W : Appearing T₂ A) (g : FrameHom T₂ T₁) (ρ : ∀ m, Rel m → (Fin m → A) → T₂)

/-- The relation symbols, translated: the degrees read through `g`. -/
def translateRho : ∀ m, Rel m → (Fin m → A) → T₁ := fun m R v => g (ρ m R v)

/-- **Geometric statements keep their value.** Translate the object and read the
degrees of the relations through `g`: the value of a geometric formula at any
tuple of elements is the translation of its old value. -/
theorem evalR_translate_of_geom {n : ℕ} (φ : Formula Rel n) (hφ : φ.IsGeom)
    (w : Fin n → A) :
    (W.translate g).evalR (translateRho g ρ) φ w = g (W.evalR ρ φ w) := by
  induction φ with
  | rel R t =>
    change g (ρ _ R (fun i => w (t i))) ⊓ (W.translate g).Etuple w = g (ρ _ R _ ⊓ W.Etuple w)
    rw [translate_Etuple, map_inf]
  | and φ ψ ihφ ihψ =>
    change (W.translate g).evalR (translateRho g ρ) φ w ⊓
        (W.translate g).evalR (translateRho g ρ) ψ w = g (W.evalR ρ φ w ⊓ W.evalR ρ ψ w)
    rw [ihφ hφ.1 w, ihψ hφ.2 w, map_inf]
  | or φ ψ ihφ ihψ =>
    change (W.translate g).evalR (translateRho g ρ) φ w ⊔
        (W.translate g).evalR (translateRho g ρ) ψ w = g (W.evalR ρ φ w ⊔ W.evalR ρ ψ w)
    rw [ihφ hφ.1 w, ihψ hφ.2 w, map_sup]
  | imp φ ψ _ _ => exact hφ.elim
  | not φ _ => exact hφ.elim
  | ex φ ih =>
    change ⨆ a, (W.translate g).evalR (translateRho g ρ) φ (Fin.cons a w) =
      g (⨆ a, W.evalR ρ φ (Fin.cons a w))
    rw [map_iSup]
    exact iSup_congr fun a => ih hφ _
  | all φ _ => exact hφ.elim

/-- **Positive statements keep at least their value.** The value of a positive
formula in the translated object is at least the translation of its old value. -/
theorem le_evalR_translate_of_pos {n : ℕ} (φ : Formula Rel n) (hφ : φ.IsPos)
    (w : Fin n → A) :
    g (W.evalR ρ φ w) ≤ (W.translate g).evalR (translateRho g ρ) φ w := by
  induction φ with
  | rel R t =>
    change g (ρ _ R (fun i => w (t i)) ⊓ W.Etuple w) ≤
      g (ρ _ R (fun i => w (t i))) ⊓ (W.translate g).Etuple w
    rw [translate_Etuple, map_inf]
  | and φ ψ ihφ ihψ =>
    change g (W.evalR ρ φ w ⊓ W.evalR ρ ψ w) ≤ _ ⊓ _
    rw [map_inf]
    exact inf_le_inf (ihφ hφ.1 w) (ihψ hφ.2 w)
  | or φ ψ ihφ ihψ =>
    change g (W.evalR ρ φ w ⊔ W.evalR ρ ψ w) ≤ _ ⊔ _
    rw [map_sup]
    exact sup_le_sup (ihφ hφ.1 w) (ihψ hφ.2 w)
  | imp φ ψ ihφ ihψ =>
    change g ((W.evalR ρ φ w ⇨ W.evalR ρ ψ w) ⊓ W.Etuple w) ≤
      ((W.translate g).evalR (translateRho g ρ) φ w ⇨
        (W.translate g).evalR (translateRho g ρ) ψ w) ⊓ (W.translate g).Etuple w
    rw [map_inf, translate_Etuple, evalR_translate_of_geom W g ρ φ hφ.1 w]
    refine inf_le_inf_right _ ?_
    refine le_himp_iff.mpr ?_
    calc g (W.evalR ρ φ w ⇨ W.evalR ρ ψ w) ⊓ g (W.evalR ρ φ w)
        = g ((W.evalR ρ φ w ⇨ W.evalR ρ ψ w) ⊓ W.evalR ρ φ w) := (map_inf _ _ _).symm
      _ ≤ g (W.evalR ρ ψ w) := OrderHomClass.monotone g himp_inf_le
      _ ≤ _ := ihψ hφ.2 w
  | not φ _ =>
    change g ((W.evalR ρ φ w)ᶜ ⊓ W.Etuple w) ≤
      ((W.translate g).evalR (translateRho g ρ) φ w)ᶜ ⊓ (W.translate g).Etuple w
    rw [map_inf, translate_Etuple, evalR_translate_of_geom W g ρ φ hφ w]
    refine inf_le_inf_right _ (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_))
    rw [← map_inf, compl_inf_self, map_bot]
  | ex φ ih =>
    change g (⨆ a, W.evalR ρ φ (Fin.cons a w)) ≤ ⨆ a, (W.translate g).evalR (translateRho g ρ)
      φ (Fin.cons a w)
    rw [map_iSup]
    exact iSup_mono fun a => ih hφ _
  | all φ ih =>
    change g (W.Etuple w ⊓ ⨅ a, (W.E a ⇨ W.evalR ρ φ (Fin.cons a w))) ≤
      (W.translate g).Etuple w ⊓ ⨅ a, ((W.translate g).E a ⇨
        (W.translate g).evalR (translateRho g ρ) φ (Fin.cons a w))
    rw [map_inf, translate_Etuple]
    refine inf_le_inf_left _ (le_iInf fun a => ?_)
    refine (Monotone.map_iInf_le (OrderHomClass.monotone g)).trans ((iInf_le _ a).trans ?_)
    refine le_himp_iff.mpr ?_
    calc g (W.E a ⇨ W.evalR ρ φ (Fin.cons a w)) ⊓ g (W.E a)
        = g ((W.E a ⇨ W.evalR ρ φ (Fin.cons a w)) ⊓ W.E a) := (map_inf _ _ _).symm
      _ ≤ g (W.evalR ρ φ (Fin.cons a w)) := OrderHomClass.monotone g himp_inf_le
      _ ≤ _ := ih hφ _

/-- The protocol with the relations read off a subobject is the protocol with the
relations given on the elements. -/
theorem eval_eq_evalR (W : Appearing T₂ A)
    (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {n : ℕ} (φ : Formula Rel n)
    (w : Fin n → A) : W.eval I φ w = W.evalR (fun _ R v => W.relVal I R v) φ w := by
  induction φ with
  | rel R t => rfl
  | and φ ψ ihφ ihψ =>
    change W.eval I φ w ⊓ W.eval I ψ w = W.evalR _ φ w ⊓ W.evalR _ ψ w
    rw [ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    change W.eval I φ w ⊔ W.eval I ψ w = W.evalR _ φ w ⊔ W.evalR _ ψ w
    rw [ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    change (W.eval I φ w ⇨ W.eval I ψ w) ⊓ W.Etuple w =
      (W.evalR _ φ w ⇨ W.evalR _ ψ w) ⊓ W.Etuple w
    rw [ihφ, ihψ]
  | not φ ih =>
    change (W.eval I φ w)ᶜ ⊓ W.Etuple w = (W.evalR _ φ w)ᶜ ⊓ W.Etuple w
    rw [ih]
  | ex φ ih =>
    change ⨆ a, W.eval I φ (Fin.cons a w) = ⨆ a, W.evalR _ φ (Fin.cons a w)
    exact iSup_congr fun a => ih _
  | all φ ih =>
    change W.Etuple w ⊓ ⨅ a, (W.E a ⇨ W.eval I φ (Fin.cons a w)) =
      W.Etuple w ⊓ ⨅ a, (W.E a ⇨ W.evalR _ φ (Fin.cons a w))
    exact congrArg (W.Etuple w ⊓ ·) (iInf_congr fun a => by rw [ih])

/-! ## Consequences for sentences and dependences -/

variable {W} {g} {ρ}

/-- **Dependences between geometric statements are carried** (Badiou, p. 171:
`φ ⇒ ψ` has the value `M` iff `φ ≤ ψ`). -/
theorem dependence_carried {n : ℕ} {φ ψ : Formula Rel n} (hφ : φ.IsGeom) (hψ : ψ.IsGeom)
    (h : ∀ w, W.evalR ρ φ w ≤ W.evalR ρ ψ w) (w : Fin n → A) :
    (W.translate g).evalR (translateRho g ρ) φ w ≤
      (W.translate g).evalR (translateRho g ρ) ψ w := by
  rw [evalR_translate_of_geom W g ρ φ hφ, evalR_translate_of_geom W g ρ ψ hψ]
  exact OrderHomClass.monotone g (h w)

/-- **Absolute truth of a positive sentence is carried.** If a positive sentence
has the value `M` in the old object it has the value `M` in the translated one. -/
theorem sentence_carried_of_pos (φ : Formula Rel 0) (hφ : φ.IsPos)
    (h : W.evalR ρ φ Fin.elim0 = ⊤) :
    (W.translate g).evalR (translateRho g ρ) φ Fin.elim0 = ⊤ := by
  refine top_le_iff.mp ?_
  have := le_evalR_translate_of_pos W g ρ φ hφ Fin.elim0
  rwa [h, map_top] at this

end Appearing

/-! ## Finite meets -/

theorem iInf_fin_succ {α : Type*} [CompleteLattice α] {m : ℕ} (x : Fin (m + 1) → α) :
    ⨅ i, x i = x 0 ⊓ ⨅ i : Fin m, x i.succ := by
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (le_iInf fun i => iInf_le _ i.succ)
  · refine le_iInf fun i => ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact inf_le_left
    · exact inf_le_right.trans (iInf_le (fun i : Fin m => x i.succ) j)

/-- A frame homomorphism preserves meets over a finite index `Fin m`. -/
theorem map_iInf_fin (g : FrameHom T₂ T₁) :
    ∀ {m : ℕ} (x : Fin m → T₂), g (⨅ i, x i) = ⨅ i, g (x i)
  | 0, x => by simp [iInf_of_isEmpty]
  | m + 1, x => by
    rw [iInf_fin_succ, iInf_fin_succ, map_inf, map_iInf_fin g]

end Algebra

/-! ## The translation is read in the topos -/

section Bridge

variable {T₂ T₁ : Type u} [Order.Frame T₂] [Order.Frame T₁] {A : Type u}
variable {Rel : ℕ → Type}

namespace Appearing

variable (W : Appearing T₂ A) (g : FrameHom T₂ T₁)

/-- **The relation symbols, translated into the topos of the new world**: the
subobject of the tuples of the translated object whose degree at a tuple of
elements is `g` of the old degree. -/
noncomputable def translateInterp (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) :
    ∀ m, Rel m → Subobject (tupleSheaf (W.translate g).atomSheaf m) :=
  fun m R => Sorted.degreeSubobject (fun _ : Unit => W.translate g) (Γ := fun _ : Fin m => ())
    (fun v => g (W.relVal I R v))

/-- At a tuple of elements, the translated relation has the translated degree. -/
theorem relVal_translateInterp (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {m : ℕ}
    (R : Rel m) (v : Fin m → A) :
    (W.translate g).relVal (translateInterp W g I) R v = g (W.relVal I R v) := by
  have hE : ∀ v : Fin m → A, g (W.relVal I R v) ≤
      Sorted.Etuple (fun _ : Unit => W.translate g) (Γ := fun _ : Fin m => ()) v := by
    intro v
    change _ ≤ (W.translate g).Etuple v
    rw [translate_Etuple]
    exact OrderHomClass.monotone g (W.relVal_le I R v)
  have hId : ∀ v v' : Fin m → A,
      g (W.relVal I R v) ⊓ Sorted.IdTuple (fun _ : Unit => W.translate g)
        (Γ := fun _ : Fin m => ()) v v' ≤ g (W.relVal I R v') := by
    intro v v'
    change g (W.relVal I R v) ⊓ ⨅ i, g (W.Id (v i) (v' i)) ≤ _
    rw [← map_iInf_fin, ← map_inf]
    refine OrderHomClass.monotone g ?_
    have h := Sorted.tupleVal_inf_IdTuple (fun _ : Unit => W) (Γ := fun _ : Fin m => ())
      (chiMap (I m R)) v v'
    exact h.le.trans inf_le_left
  exact Sorted.degreeSubobject_eltTuple (fun _ : Unit => W.translate g)
    (Γ := fun _ : Fin m => ()) hE hId v

set_option linter.unusedVariables false in
theorem translate_rho_eq (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) :
    (fun (m : ℕ) (R : Rel m) (v : Fin m → A) =>
      (W.translate g).relVal (translateInterp W g I) R v) =
      translateRho g (fun m R v => W.relVal I R v) :=
  funext fun _ => funext fun R => funext fun v => W.relVal_translateInterp g I R v

/-- **Geometric formulas keep their topos value.** For an object of a world over
`T₂` and a frame homomorphism `g : T₂ → T₁`, the forcing value of a geometric
formula at the section of any tuple of elements, in the translated object of
the world over `T₁`, is `g` of its old value. -/
theorem force_translate_of_geom
    (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {n : ℕ} (φ : Formula Rel n)
    (hφ : φ.IsGeom) (w : Fin n → A) :
    force (translateInterp W g I) φ ((W.translate g).eltTuple w) =
      g (force I φ (W.eltTuple w)) := by
  rw [(W.translate g).force_eltTuple' _ φ w, W.force_eltTuple' I φ w,
    eval_eq_evalR, eval_eq_evalR, translate_rho_eq,
    evalR_translate_of_geom W g _ φ hφ w]

/-- **Positive formulas keep at least their topos value.** -/
theorem le_force_translate_of_pos
    (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) {n : ℕ} (φ : Formula Rel n)
    (hφ : φ.IsPos) (w : Fin n → A) :
    g (force I φ (W.eltTuple w)) ≤
      force (translateInterp W g I) φ ((W.translate g).eltTuple w) := by
  rw [(W.translate g).force_eltTuple' _ φ w, W.force_eltTuple' I φ w,
    eval_eq_evalR, eval_eq_evalR, translate_rho_eq]
  exact le_evalR_translate_of_pos W g _ φ hφ w

/-- **A geometric sentence keeps its value**, in the topos of the new world. -/
theorem sentence_translate_of_geom
    (I : ∀ m, Rel m → Subobject (tupleSheaf W.atomSheaf m)) (φ : Formula Rel 0)
    (hφ : φ.IsGeom) :
    (chiMap (sem (translateInterp W g I) φ)).val (tup ((W.translate g).eltTuple Fin.elim0)) =
      g ((chiMap (sem I φ)).val (tup (W.eltTuple Fin.elim0))) := by
  rw [chiMap_sem_val, chiMap_sem_val]
  exact W.force_translate_of_geom g I φ hφ Fin.elim0

end Appearing

end Bridge

/-! ## Which translations keep the whole logic -/

section CompleteHeyting

variable {T₂ T₁ : Type u} [Order.Frame T₂] [Order.Frame T₁] {A : Type u} {Rel : ℕ → Type}

/-- **A complete Heyting homomorphism**: a frame homomorphism that also preserves
dependence (`⇨`) and arbitrary meets. Examples: the identity and the isomorphisms, and
every frame homomorphism out of a complete Boolean algebra
(`isCompleteHeyting_of_boolean`). -/
structure IsCompleteHeyting (g : FrameHom T₂ T₁) : Prop where
  map_himp : ∀ a b : T₂, g (a ⇨ b) = g a ⇨ g b
  map_iInf : ∀ (ι : Type u) (x : ι → T₂), g (⨅ i, x i) = ⨅ i, g (x i)

namespace IsCompleteHeyting

variable {g : FrameHom T₂ T₁}

/-- A complete Heyting homomorphism preserves the reverse. -/
theorem map_compl (hg : IsCompleteHeyting g) (a : T₂) : g aᶜ = (g a)ᶜ := by
  rw [← himp_bot, hg.map_himp, map_bot, himp_bot]

end IsCompleteHeyting

/-- **`g` keeps the whole logic**: every formula, over every object of every world
over `T₂`, with every interpretation of its relations, has as its value in the
translated object the translation of its old value. -/
def PreservesLogic (g : FrameHom T₂ T₁) : Prop :=
  ∀ (Rel : ℕ → Type) {A : Type u} (W : Appearing T₂ A) (ρ : ∀ m, Rel m → (Fin m → A) → T₂)
    {n : ℕ} (φ : Formula Rel n) (w : Fin n → A),
    (W.translate g).evalR (Appearing.translateRho g ρ) φ w = g (W.evalR ρ φ w)

namespace Appearing

variable (W : Appearing T₂ A) {g : FrameHom T₂ T₁}

/-- **Complete Heyting homomorphisms keep every formula.** -/
theorem evalR_translate_of_completeHeyting (hg : IsCompleteHeyting g)
    (ρ : ∀ m, Rel m → (Fin m → A) → T₂) {n : ℕ} (φ : Formula Rel n) (w : Fin n → A) :
    (W.translate g).evalR (translateRho g ρ) φ w = g (W.evalR ρ φ w) := by
  induction φ with
  | rel R t =>
    change g (ρ _ R (fun i => w (t i))) ⊓ (W.translate g).Etuple w = g (ρ _ R _ ⊓ W.Etuple w)
    rw [translate_Etuple, map_inf]
  | and φ ψ ihφ ihψ =>
    change (W.translate g).evalR (translateRho g ρ) φ w ⊓
        (W.translate g).evalR (translateRho g ρ) ψ w = g (W.evalR ρ φ w ⊓ W.evalR ρ ψ w)
    rw [ihφ w, ihψ w, map_inf]
  | or φ ψ ihφ ihψ =>
    change (W.translate g).evalR (translateRho g ρ) φ w ⊔
        (W.translate g).evalR (translateRho g ρ) ψ w = g (W.evalR ρ φ w ⊔ W.evalR ρ ψ w)
    rw [ihφ w, ihψ w, map_sup]
  | imp φ ψ ihφ ihψ =>
    change ((W.translate g).evalR (translateRho g ρ) φ w ⇨
        (W.translate g).evalR (translateRho g ρ) ψ w) ⊓ (W.translate g).Etuple w =
      g ((W.evalR ρ φ w ⇨ W.evalR ρ ψ w) ⊓ W.Etuple w)
    rw [ihφ w, ihψ w, map_inf, hg.map_himp, translate_Etuple]
  | not φ ih =>
    change ((W.translate g).evalR (translateRho g ρ) φ w)ᶜ ⊓ (W.translate g).Etuple w =
      g ((W.evalR ρ φ w)ᶜ ⊓ W.Etuple w)
    rw [ih w, map_inf, hg.map_compl, translate_Etuple]
  | ex φ ih =>
    change ⨆ a, (W.translate g).evalR (translateRho g ρ) φ (Fin.cons a w) =
      g (⨆ a, W.evalR ρ φ (Fin.cons a w))
    rw [map_iSup]
    exact iSup_congr fun a => ih _
  | all φ ih =>
    change (W.translate g).Etuple w ⊓ ⨅ a, ((W.translate g).E a ⇨
        (W.translate g).evalR (translateRho g ρ) φ (Fin.cons a w)) =
      g (W.Etuple w ⊓ ⨅ a, (W.E a ⇨ W.evalR ρ φ (Fin.cons a w)))
    rw [map_inf, hg.map_iInf, translate_Etuple]
    refine congrArg (g (W.Etuple w) ⊓ ·) (iInf_congr fun a => ?_)
    rw [ih, hg.map_himp]
    rfl

end Appearing

theorem IsCompleteHeyting.preservesLogic {g : FrameHom T₂ T₁} (hg : IsCompleteHeyting g) :
    PreservesLogic g :=
  fun _ _ W ρ _ φ w => W.evalR_translate_of_completeHeyting hg ρ φ w

/-! ### Necessity: the witnesses -/

/-- The object with elements `ι`, all of full existence, and distinct elements
fully distinct (`Id i j = M` if `i = j`, `µ` otherwise). -/
noncomputable def Appearing.discreteFull (T : Type u) [Order.Frame T] (ι : Type u) :
    Appearing T ι := by
  classical
  exact
  { Id := fun i j => if i = j then ⊤ else ⊥
    symm := fun i j => by simp [eq_comm]
    trans := fun i j k => by
      by_cases h1 : i = j <;> by_cases h2 : j = k <;> simp [h1, h2] }

theorem Appearing.discreteFull_E (T : Type u) [Order.Frame T] (ι : Type u) (i : ι) :
    (Appearing.discreteFull T ι).E i = ⊤ := by
  classical
  simp [Appearing.E, Appearing.discreteFull]

/-- **The implication is a witness.** In the one-element object, two degrees `a`
and `b` are the values of two relations, and "`R` implies `S`" has the value
`a ⇨ b`. -/
theorem PreservesLogic.map_himp {g : FrameHom T₂ T₁} (hg : PreservesLogic g) (a b : T₂) :
    g (a ⇨ b) = g a ⇨ g b := by
  have h := hg (fun _ => Bool) (Appearing.discreteFull T₂ PUnit) (fun _ r _ => cond r a b)
    (.imp (.rel (n := 0) (m := 0) true Fin.elim0) (.rel (n := 0) (m := 0) false Fin.elim0))
    Fin.elim0
  simp [Appearing.evalR, Appearing.translateRho, Appearing.Etuple_elim0] at h
  exact h.symm

/-- **The universal quantifier is a witness.** Over the object with elements `ι`,
all of full existence, "for all `x`, `R(x)`" has the value `Π_i x_i` when `R(i) = x_i`. -/
theorem PreservesLogic.map_iInf {g : FrameHom T₂ T₁} (hg : PreservesLogic g) (ι : Type u)
    (x : ι → T₂) : g (⨅ i, x i) = ⨅ i, g (x i) := by
  have h := hg (fun _ => Bool) (Appearing.discreteFull T₂ ι)
    (fun _ _ v => ⨅ i, x (v i))
    (.all (.rel (n := 1) (m := 1) true (fun _ => 0))) Fin.elim0
  simp [Appearing.evalR, Appearing.translateRho, Appearing.Etuple_elim0,
    Appearing.Etuple_cons, Appearing.discreteFull_E] at h
  exact h.symm

/-- **Exactly the complete Heyting homomorphisms keep the whole logic.** -/
theorem preservesLogic_iff {g : FrameHom T₂ T₁} :
    PreservesLogic g ↔ IsCompleteHeyting g :=
  ⟨fun hg => ⟨hg.map_himp, hg.map_iInf⟩, IsCompleteHeyting.preservesLogic⟩

/-! ### Out of a classical world, everything is kept -/

/-- In a Heyting algebra, dependence on an element that has a complement `y` is
`z ⊔ y`. -/
theorem himp_eq_sup_of_isCompl {α : Type*} [HeytingAlgebra α] {x y : α} (h : IsCompl x y)
    (z : α) : x ⇨ z = z ⊔ y := by
  apply le_antisymm
  · calc x ⇨ z = (x ⇨ z) ⊓ (x ⊔ y) := by rw [h.sup_eq_top, inf_top_eq]
      _ = ((x ⇨ z) ⊓ x) ⊔ ((x ⇨ z) ⊓ y) := inf_sup_left _ _ _
      _ ≤ z ⊔ y := sup_le_sup himp_inf_le inf_le_right
  · refine sup_le le_himp ?_
    rw [le_himp_iff, inf_comm, h.inf_eq_bot]
    exact bot_le

/-- In a frame, the reverse of a join is the meet of the reverses. -/
theorem compl_iSup_frame {α : Type*} [Order.Frame α] {ι : Sort*} (f : ι → α) :
    (⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ := by
  simp only [← himp_bot, iSup_himp_eq]

/-- **Out of a classical world every translation is a complete Heyting
homomorphism.** If the transcendental `T₂` is a complete Boolean algebra, every
frame homomorphism out of it preserves dependence and arbitrary meets: the
reverse of a degree has to go to the complement of its image, and "for all" is
"not, for some, not". So a classical world loses nothing when it is read in any
other world. -/
theorem isCompleteHeyting_of_boolean {T₂ T₁ : Type u} [CompleteBooleanAlgebra T₂]
    [Order.Frame T₁] (g : FrameHom T₂ T₁) : IsCompleteHeyting g where
  map_himp a b := by
    rw [himp_eq, map_sup, himp_eq_sup_of_isCompl (isCompl_compl.map g) (g b)]
  map_iInf ι x := by
    have hc : ∀ a : T₂, g aᶜ = (g a)ᶜ := fun a => ((isCompl_compl (x := a)).map g).compl_eq.symm
    have hcc : ∀ a : T₂, (g a)ᶜᶜ = g a := fun a => by
      have h : IsCompl (g a) (g aᶜ) := (isCompl_compl (x := a)).map g
      rw [h.compl_eq, h.symm.compl_eq]
    calc g (⨅ i, x i) = g ((⨆ i, (x i)ᶜ)ᶜ) := by rw [compl_iSup]; simp
      _ = (⨆ i, g ((x i)ᶜ))ᶜ := by rw [hc, map_iSup]
      _ = ⨅ i, g (x i) := by
        rw [compl_iSup_frame]
        exact iInf_congr fun i => by rw [hc, hcc]

end CompleteHeyting

end LogicsOfWorlds
