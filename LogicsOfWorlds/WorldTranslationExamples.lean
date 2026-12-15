import LogicsOfWorlds.WorldTranslation
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.FinCases

/-!
# What does not travel: three translations and the statements they break

`WorldTranslation.lean` proves that geometric statements keep their value along
a translation `g : T₂ → T₁`, positive statements keep at least their value, and
only complete Heyting homomorphisms keep everything. This file shows that
nothing more can be said, with two small translations and the one-point and the
countable object of a world:

* **A chain into a classical world** (`chainHom : Fin 3 → Set Bool`). The
  three-valued transcendental `0 < m < M` is read in the four-valued classical
  one, `m` becoming the place `true`.
  * *Negation is not kept* (`neg_not_kept`): a proposition of degree `m` has
    the reverse `0` in the chain (it holds nowhere), but its reverse reads
    `{false}` in the classical world.
  * *A truth is lost* (`double_neg_truth_lost`): "not not `R`" is absolutely
    true in the chain, since the reverse of `m` is `0` and the reverse of `0`
    is `M`; in the classical world it holds only at `true`. So positive
    statements are exactly what the inequality theorem covers: a double
    negation is not positive, and the inequality fails *in the other
    direction* here.
* **An infinite chain into the two-valued world** (`finiteHom : ℕ∞ᵒᵈ → Prop`),
  `x ↦ (x ≠ ⊥)`. *The universal quantifier is not kept* (`forall_not_kept`):
  in the countable object, "every `n` is large", where `n` is large to the
  degree `n`, has the value `µ`; read in the two-valued world every `n` is
  large and the statement has the value `M`. So a positive statement can gain
  value, never lose it, and gains happen.
-/

universe u

namespace LogicsOfWorlds

/-! ## Monotone maps out of a finite chain are frame homomorphisms -/

/-- **A monotone map out of a finite complete chain that preserves `µ` and `M`
is a frame homomorphism.** In a chain a finite join is attained, so nothing else
has to be checked. -/
noncomputable def frameHomOfChain {α β : Type*} [CompleteLinearOrder α] [Finite α]
    [CompleteLattice β] (f : α → β) (hmono : Monotone f) (hbot : f ⊥ = ⊥)
    (htop : f ⊤ = ⊤) : FrameHom α β where
  toFun := f
  map_inf' a b := by
    rcases le_total a b with h | h
    · rw [inf_eq_left.mpr h, inf_eq_left.mpr (hmono h)]
    · rw [inf_eq_right.mpr h, inf_eq_right.mpr (hmono h)]
  map_top' := htop
  map_sSup' S := by
    by_cases hS : S.Nonempty
    · have hmem : sSup S ∈ S := hS.csSup_mem (Set.toFinite S)
      apply le_antisymm
      · exact le_sSup ⟨_, hmem, rfl⟩
      · exact sSup_le fun y ⟨s, hs, hsy⟩ => hsy ▸ hmono (le_sSup hs)
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, sSup_empty, Set.image_empty, sSup_empty]
      exact hbot

/-! ## A chain into a classical world -/

/-- The three degrees `µ < m < M`, read in the four-valued classical world
`Set Bool` as `∅`, `{true}`, everything. -/
noncomputable def chainMap : Fin 3 → Set Bool := ![∅, {true}, Set.univ]

theorem chainMap_monotone : Monotone chainMap := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  fin_cases i
  · simp [chainMap]
  · simp [chainMap]

/-- **The translation of the chain.** -/
noncomputable def chainHom : FrameHom (Fin 3) (Set Bool) :=
  frameHomOfChain chainMap chainMap_monotone rfl rfl

@[simp] theorem chainHom_zero : chainHom 0 = ∅ := rfl
@[simp] theorem chainHom_one : chainHom 1 = {true} := rfl
@[simp] theorem chainHom_two : chainHom 2 = Set.univ := rfl

/-- In a chain, the reverse of a degree that is not `µ` is `µ`. -/
theorem compl_eq_bot_of_ne_bot {α : Type*} [CompleteLinearOrder α] {a : α} (h : a ≠ ⊥) :
    aᶜ = ⊥ := by
  have h1 : aᶜ ⊓ a = ⊥ := compl_inf_self a
  rcases le_total aᶜ a with h2 | h2
  · rw [inf_eq_left.mpr h2] at h1
    exact h1
  · rw [inf_eq_right.mpr h2] at h1
    exact absurd h1 h

/-- A proposition, as a formula with one relation symbol of arity `0`. -/
def proposition : Formula (fun _ => Unit) 0 := .rel (n := 0) (m := 0) () Fin.elim0

/-- The one-element object of full existence: the unit of the world. -/
noncomputable abbrev unitObj (T : Type u) [Order.Frame T] : Appearing T PUnit.{u + 1} :=
  Appearing.discreteFull T PUnit

theorem unitObj_Etuple (T : Type u) [Order.Frame T] :
    (unitObj T).Etuple (Fin.elim0 : Fin 0 → PUnit) = ⊤ := Appearing.Etuple_elim0 _

/-- **Negation is not kept.** The proposition `R` has the degree `m` in the chain.
Its reverse is `µ`: it holds nowhere. Translated, the degree of `R` is `{true}` and
the reverse of `R` is `{false}`: so the value of "not `R`" is the translation of
its old value, `∅`, plus the new place `false`. -/
theorem neg_not_kept :
    chainHom ((unitObj (Fin 3)).evalR (fun _ _ _ => (1 : Fin 3)) (.not proposition) Fin.elim0) <
      ((unitObj (Fin 3)).translate chainHom).evalR
        (Appearing.translateRho chainHom (fun _ _ _ => (1 : Fin 3))) (.not proposition)
        Fin.elim0 := by
  have h1 : ((1 : Fin 3))ᶜ = 0 := compl_eq_bot_of_ne_bot (by decide)
  have h2 : ({true} : Set Bool)ᶜ = {false} := by
    ext x
    cases x <;> simp
  simp only [Appearing.evalR, proposition, Appearing.translateRho, unitObj_Etuple,
    Appearing.translate_Etuple, inf_top_eq, h1, map_top]
  rw [chainHom_zero, chainHom_one, h2]
  exact Set.empty_ssubset.mpr ⟨false, rfl⟩

/-- **A truth is lost.** "Not not `R`", with `R` of degree `m`, is absolutely true
in the chain (the reverse of `m` is `µ` and the reverse of `µ` is `M`), but in the
classical world it holds only at the place `true`. The sentence is not positive,
and the inequality of the theorem fails here in the other direction. -/
theorem double_neg_truth_lost :
    (unitObj (Fin 3)).evalR (fun _ _ _ => (1 : Fin 3)) (.not (.not proposition)) Fin.elim0 = ⊤ ∧
      ((unitObj (Fin 3)).translate chainHom).evalR
        (Appearing.translateRho chainHom (fun _ _ _ => (1 : Fin 3))) (.not (.not proposition))
        Fin.elim0 ≠ ⊤ := by
  have h1 : ((1 : Fin 3))ᶜ = 0 := compl_eq_bot_of_ne_bot (by decide)
  have h0 : ((0 : Fin 3))ᶜ = ⊤ := by rw [show (0 : Fin 3) = ⊥ from rfl, compl_bot]
  have h2 : ({true} : Set Bool)ᶜ = {false} := by
    ext x
    cases x <;> simp
  have h3 : ({false} : Set Bool)ᶜ = {true} := by
    ext x
    cases x <;> simp
  refine ⟨?_, ?_⟩
  · simp [Appearing.evalR, proposition, unitObj_Etuple, h1, h0]
  · simp only [Appearing.evalR, proposition, Appearing.translateRho, unitObj_Etuple,
      Appearing.translate_Etuple, inf_top_eq, map_top, chainHom_one, h2, h3]
    intro h
    have : false ∈ ({true} : Set Bool) := by
      rw [show ({true} : Set Bool) = ⊤ from h]
      trivial
    simp at this

/-! ## An infinite chain into the two-valued world -/

/-- In a nontrivial complete chain, `x ↦ (x ≠ µ)` is a frame homomorphism to the
two-valued transcendental `Prop`: a finite meet of nonzero degrees is nonzero,
and a join is nonzero iff one of its terms is. -/
noncomputable def neBotHom (α : Type*) [CompleteLinearOrder α] [Nontrivial α] :
    FrameHom α Prop where
  toFun x := x ≠ ⊥
  map_inf' a b := by
    change (a ⊓ b ≠ ⊥) = (a ≠ ⊥ ∧ b ≠ ⊥)
    apply propext
    rw [ne_eq, ne_eq, ne_eq, min_eq_bot]
    tauto
  map_top' := by
    change (⊤ ≠ (⊥ : α)) = True
    exact eq_true top_ne_bot
  map_sSup' S := by
    change (sSup S ≠ ⊥) = sSup ((fun x => x ≠ ⊥) '' S)
    apply propext
    rw [sSup_Prop_eq, ne_eq, sSup_eq_bot]
    constructor
    · intro h
      by_contra hno
      exact h fun x hx => by_contra fun hx' => hno ⟨_, ⟨x, hx, rfl⟩, hx'⟩
    · rintro ⟨p, ⟨x, hx, rfl⟩, hp⟩ h
      exact hp (h x hx)

/-- The chain `ℕ∞` with its order reversed, `... < 2 < 1 < 0`, with the value `µ`
at infinity. -/
abbrev Chain : Type := OrderDual ENat

/-- **The translation of the infinite chain** into the two-valued world:
the degree `n` becomes `M`, the degree at infinity becomes `µ`. -/
noncomputable def finiteHom : FrameHom Chain Prop := neBotHom Chain

/-- The countable object of a world: elements `0, 1, 2, …`, all of full existence. -/
noncomputable abbrev natObj (T : Type) [Order.Frame T] : Appearing T ℕ :=
  Appearing.discreteFull T ℕ

/-- "Every `n` is large": the proposition `L(n)`, where the degree of `n` in the
chain is `n` itself, quantified over the countable object. -/
def everyLarge : Formula (fun _ => Unit) 0 := .all (.rel (n := 1) (m := 1) () (fun _ => 0))

/-- The degree to which `n` is large: the degree `n` of the chain. -/
noncomputable def largeRho : ∀ m, Unit → (Fin m → ℕ) → Chain :=
  fun _ _ v => ⨅ i, OrderDual.toDual ((v i : ℕ) : ℕ∞)

/-- **The universal quantifier is not kept.** In the countable object of the chain,
"every `n` is large" has the value `µ`: the degrees `n` have the meet `µ` (the
infimum of `n` over all `n` is the point at infinity). Read in the two-valued
world each `n` is large to the degree `M`, and the statement has the value `M`.
A positive statement gains value (`g ‖φ‖ ≤ ‖φ‖'`) and here it gains all. -/
theorem forall_not_kept :
    (natObj Chain).evalR largeRho everyLarge Fin.elim0 = ⊥ ∧
      ((natObj Chain).translate finiteHom).evalR (Appearing.translateRho finiteHom largeRho)
        everyLarge Fin.elim0 = ⊤ := by
  have hE : ∀ (T : Type) [Order.Frame T] (a : ℕ), (natObj T).E a = ⊤ :=
    fun T _ a => Appearing.discreteFull_E T ℕ a
  have key : (⨅ a : ℕ, OrderDual.toDual ((a : ℕ) : ENat) : Chain) = ⊥ := by
    have h : (⨆ a : ℕ, ((a : ℕ) : ENat)) = ⊤ :=
      ENat.iSup_natCast_eq_top.mpr (by simp)
    calc (⨅ a : ℕ, OrderDual.toDual ((a : ℕ) : ENat) : Chain)
        = OrderDual.toDual (⨆ a : ℕ, ((a : ℕ) : ENat)) := rfl
      _ = OrderDual.toDual ⊤ := by rw [h]
      _ = ⊥ := rfl
  refine ⟨?_, ?_⟩
  · simp only [everyLarge, Appearing.evalR, Appearing.Etuple_elim0, Appearing.Etuple_cons, hE,
      top_inf_eq, inf_top_eq, top_himp, largeRho, Fin.cons_zero, iInf_unique]
    exact key
  · simp only [everyLarge, Appearing.evalR, Appearing.Etuple_elim0, Appearing.Etuple_cons,
      Appearing.translate_E, hE, map_top, top_inf_eq, inf_top_eq, top_himp,
      Appearing.translateRho, finiteHom, largeRho, Fin.cons_zero, iInf_unique]
    refine eq_top_iff.mpr (le_iInf fun a => ?_)
    exact fun _ h => ENat.natCast_ne_top a h

end LogicsOfWorlds

