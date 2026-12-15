/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZFCForcing.Syntax
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.SetTheory.ZFC.Cardinal
public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Soundness of `ZFC` in `ZFSet` and Exact Faithfulness of `CH_sentence`

Equips Mathlib's `ZFSet.{u}` with the canonical `L_ZFC`-structure `(· ∈ ·)` and proves:

1. `zfSet_models_ZFC`: `ZFSet.{u} ⊨ ZFC`, giving unconditional `ZFC_consistent` and
   `exists_countable_ZFC_model`.
2. Full realization equivalences in `ZFSet.{u}` for all set-theoretic predicates defined in
   `ZFCForcing.Syntax`.
3. `CH_sentence_faithful`: `(ZFSet.{0} ⊨ CH_sentence) ↔ ContinuumHypothesis`.
(Vendored copy: the upstream section 4b on `E1127_sentence` and its geometry imports are removed.)
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set
open scoped Cardinal Ordinal FirstOrder BigOperators

universe u

namespace ZFCForcing

/-- The Continuum Hypothesis: `𝔠 = ℵ₁`. (Moved here from the original `Geometry.lean`.) -/
def ContinuumHypothesis : Prop :=
  Cardinal.continuum = Cardinal.aleph (1 : Ordinal.{0})

namespace L_ZFC

/-! ### 1. Canonical `L_ZFC`-Structure on `ZFSet` -/

/-- Canonical `L_ZFC`-structure on Mathlib's `ZFSet.{u}` interpreting `∈ₘ` as `ZFSet`'s membership. -/
instance zfSetStructure : L_ZFC.Structure ZFSet.{u} where
  funMap := fun f => PEmpty.elim f
  RelMap := fun {n} r xs =>
    match n, r with
    | 2, PUnit.unit => xs 0 ∈ xs 1

@[simp]
lemma zfSet_mem_iff (x y : ZFSet.{u}) : (x ∈ₘ y) ↔ x ∈ y := Iff.rfl

private lemma zfSet_mk_func_mem (F : ZFSet.{u}) (i : F.out.Type) :
    ZFSet.mk (F.out.Func i) ∈ F := by
  have h : ZFSet.mk (F.out.Func i) ∈ ZFSet.mk F.out :=
    ZFSet.mk_mem_iff.mpr ⟨i, PSet.Equiv.refl _⟩
  rwa [ZFSet.mk_out] at h

/-- Construct the graph of any Lean function `g : X → Y` on `ZFSet` elements as a `ZFSet`. -/
private noncomputable def zfGraph {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.{u} :=
  ZFSet.range fun i : X.out.Type =>
    ZFSet.pair (ZFSet.mk (X.out.Func i)) (g ⟨ZFSet.mk (X.out.Func i), zfSet_mk_func_mem X i⟩).1

private lemma mem_zfGraph_iff {X Y : ZFSet.{u}} (g : X → Y) (p : ZFSet.{u}) :
    p ∈ zfGraph g ↔ ∃ x : X, p = ZFSet.pair x.1 (g x).1 := by
  simp only [zfGraph, ZFSet.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨ZFSet.mk (X.out.Func i), zfSet_mk_func_mem X i⟩, rfl⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    have hx' := hx
    rw [← ZFSet.mk_out X, ← ZFSet.mk_out x, ZFSet.mk_mem_iff] at hx'
    rcases hx' with ⟨i, hi⟩
    have heq : ZFSet.mk (X.out.Func i) = x := by
      rw [← ZFSet.mk_out x]
      exact ZFSet.sound hi.symm
    refine ⟨i, ?_⟩
    have hsub : (⟨ZFSet.mk (X.out.Func i), zfSet_mk_func_mem X i⟩ : X) = ⟨x, hx⟩ :=
      Subtype.ext heq
    rw [hsub]
    exact congrArg (fun a => ZFSet.pair a _) heq

private lemma zfGraph_isFunc {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.IsFunc X Y (zfGraph g) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases (mem_zfGraph_iff g p).mp hp with ⟨x, rfl⟩
    exact ZFSet.pair_mem_prod.mpr ⟨x.2, (g x).2⟩
  · intro x hx
    refine ⟨(g ⟨x, hx⟩).1, (mem_zfGraph_iff g _).mpr ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    intro y hy
    rcases (mem_zfGraph_iff g _).mp hy with ⟨x', hx'⟩
    have hx_eq : x = x'.1 := (ZFSet.pair_inj.mp hx').1
    have hy_eq : y = (g x').1 := (ZFSet.pair_inj.mp hx').2
    have hsub : x' = ⟨x, hx⟩ := Subtype.ext hx_eq.symm
    rw [hy_eq, hsub]

/-- Extract the underlying Lean function `X → Y` from a `ZFSet` function `f`. -/
noncomputable def zfToFun {X Y f : ZFSet.{u}} (hf : ZFSet.IsFunc X Y f) : X → Y :=
  fun x =>
    have hex : ∃ y, ZFSet.pair x.1 y ∈ f := (hf.2 x.1 x.2).exists
    let y := Classical.choose hex
    have hyf : ZFSet.pair x.1 y ∈ f := Classical.choose_spec hex
    have hyY : y ∈ Y := (ZFSet.pair_mem_prod.mp (hf.1 hyf)).2
    ⟨y, hyY⟩

private lemma pair_mem_iff_zfToFun {X Y f : ZFSet.{u}} (hf : ZFSet.IsFunc X Y f)
    (x : X) (y : ZFSet.{u}) :
    ZFSet.pair x.1 y ∈ f ↔ y = (zfToFun hf x).1 := by
  have hspec : ZFSet.pair x.1 (zfToFun hf x).1 ∈ f :=
    Classical.choose_spec (hf.2 x.1 x.2).exists
  constructor
  · intro h
    exact (hf.2 x.1 x.2).unique h hspec
  · rintro rfl
    exact hspec

/-- Subsets of `X : ZFSet.{u}` correspond bijectively to elements of `ZFSet.powerset X`. -/
private noncomputable def zfOfSet {X : ZFSet.{u}} (S : Set X) : ZFSet.{u} :=
  X.sep fun x => ∃ hx : x ∈ X, ⟨x, hx⟩ ∈ S

private lemma mem_zfOfSet_iff {X : ZFSet.{u}} (S : Set X) (x : ZFSet.{u}) :
    x ∈ zfOfSet S ↔ ∃ hx : x ∈ X, ⟨x, hx⟩ ∈ S := by
  simp only [zfOfSet, ZFSet.mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private lemma zfOfSet_subset {X : ZFSet.{u}} (S : Set X) : zfOfSet S ⊆ X :=
  fun _ hx => (mem_zfOfSet_iff S _).mp hx |>.1

/-- Convert `x : ZFSet.{u}` to a `Type u` via `Shrink x`. -/
private lemma card_le_iff_exists_inj {X Y : ZFSet.{u}} :
    X.card ≤ Y.card ↔ ∃ g : X → Y, Function.Injective g := by
  constructor
  · intro h
    have h' : #(Shrink.{u} X) ≤ #(Shrink.{u} Y) := h
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp h'
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    exact ⟨fun x => eY.symm (f (eX x)),
      eY.symm.injective.comp (f.injective.comp eX.injective)⟩
  · rintro ⟨g, hg⟩
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    exact Cardinal.mk_le_of_injective (eY.injective.comp (hg.comp eX.symm.injective))

private lemma card_eq_iff_exists_bij {X Y : ZFSet.{u}} :
    X.card = Y.card ↔ ∃ g : X → Y, Function.Bijective g := by
  constructor
  · intro h
    have h' : #(Shrink.{u} X) = #(Shrink.{u} Y) := h
    obtain ⟨f⟩ := Cardinal.eq.mp h'
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    let e : X ≃ Y := eX.trans (f.trans eY.symm)
    exact ⟨e, e.bijective⟩
  · rintro ⟨g, hg⟩
    let e : X ≃ Y := Equiv.ofBijective g hg
    let eX : X ≃ Shrink.{u} X := equivShrink X
    let eY : Y ≃ Shrink.{u} Y := equivShrink Y
    exact Cardinal.mk_congr (eX.symm.trans (e.trans eY))

/-! ### 2. Realization of Set-Theoretic Predicates in `ZFSet` -/

lemma zfSet_opair_iff (p a b : ZFSet.{u}) :
    (∃ s₁ s₂ : ZFSet.{u},
      (∀ z, z ∈ s₁ ↔ z = a) ∧
      (∀ z, z ∈ s₂ ↔ z = a ∨ z = b) ∧
      (∀ z, z ∈ p ↔ z = s₁ ∨ z = s₂)) ↔ p = ZFSet.pair a b := by
  constructor
  · rintro ⟨s₁, s₂, h₁, h₂, h₃⟩
    have hs₁ : s₁ = ({a} : ZFSet.{u}) := by ext z; simp [h₁]
    have hs₂ : s₂ = ({a, b} : ZFSet.{u}) := by ext z; simp [h₂]
    subst hs₁ hs₂
    ext z
    simp [ZFSet.pair, h₃]
  · rintro rfl
    refine ⟨{a}, {a, b}, ?_, ?_, ?_⟩
    · intro z; simp
    · intro z; simp
    · intro z; simp [ZFSet.pair]

@[simp]
lemma zfSet_realize_opairF {n : ℕ} (p a b : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (opairF p a b).Realize v xs ↔ xs p = ZFSet.pair (xs a) (xs b) := by
  simpa using zfSet_opair_iff (xs p) (xs a) (xs b)

@[simp]
lemma zfSet_realize_memOpairF {n : ℕ} (r a b : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (memOpairF r a b).Realize v xs ↔ ZFSet.pair (xs a) (xs b) ∈ xs r := by
  simp only [realize_memOpairF, zfSet_mem_iff, zfSet_opair_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact hp
  · intro h; exact ⟨ZFSet.pair (xs a) (xs b), h, rfl⟩

@[simp]
lemma zfSet_realize_isFuncF {n : ℕ} (f X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFuncF f X Y).Realize v xs ↔ ZFSet.IsFunc (xs X) (xs Y) (xs f) := by
  simp only [isFuncF, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, zfSet_realize_opairF,
    zfSet_realize_memOpairF, realize_eqF, zfSet_mem_iff, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc, ZFSet.IsFunc, ZFSet.subset_def, ZFSet.mem_prod]
  constructor
  · rintro ⟨hsub, htot⟩
    refine ⟨hsub, fun x hx => ?_⟩
    obtain ⟨y, _, hxy, huniq⟩ := htot x hx
    exact ⟨y, hxy, fun y' hy' => huniq y' hy'⟩
  · rintro ⟨hsub, htot⟩
    refine ⟨hsub, fun x hx => ?_⟩
    obtain ⟨y, hxy, huniq⟩ := htot x hx
    obtain ⟨_, _, b, hbY, heq⟩ := hsub (ZFSet.pair x y) hxy
    have hby : b = y := (ZFSet.pair_inj.mp heq).2.symm
    exact ⟨y, hby ▸ hbY, hxy, fun y' hxy' => huniq y' hxy'⟩

@[simp]
lemma zfSet_realize_isInjF {n : ℕ} (f X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isInjF f X Y).Realize v xs ↔
      ZFSet.IsFunc (xs X) (xs Y) (xs f) ∧
      ∀ x₁ ∈ xs X, ∀ x₂ ∈ xs X, ∀ y ∈ xs Y,
        ZFSet.pair x₁ y ∈ xs f → ZFSet.pair x₂ y ∈ xs f → x₁ = x₂ := by
  simp only [isInjF, BoundedFormula.realize_inf, zfSet_realize_isFuncF, realize_ballF,
    BoundedFormula.realize_imp, zfSet_realize_memOpairF, realize_eqF, zfSet_mem_iff,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hf, hinj⟩
    exact ⟨hf, fun x₁ hx₁ x₂ hx₂ y hy h₁ h₂ => hinj x₁ hx₁ x₂ hx₂ y hy ⟨h₁, h₂⟩⟩
  · rintro ⟨hf, hinj⟩
    exact ⟨hf, fun x₁ hx₁ x₂ hx₂ y hy ⟨h₁, h₂⟩ => hinj x₁ hx₁ x₂ hx₂ y hy h₁ h₂⟩

@[simp]
lemma zfSet_realize_isBijF {n : ℕ} (f X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isBijF f X Y).Realize v xs ↔
      ZFSet.IsFunc (xs X) (xs Y) (xs f) ∧
      (∀ x₁ ∈ xs X, ∀ x₂ ∈ xs X, ∀ y ∈ xs Y,
        ZFSet.pair x₁ y ∈ xs f → ZFSet.pair x₂ y ∈ xs f → x₁ = x₂) ∧
      (∀ y ∈ xs Y, ∃ x ∈ xs X, ZFSet.pair x y ∈ xs f) := by
  simp only [isBijF, BoundedFormula.realize_inf, zfSet_realize_isInjF, realize_ballF,
    realize_bexF, zfSet_realize_memOpairF, zfSet_mem_iff, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  tauto

@[simp]
lemma zfSet_realize_cardLeF {n : ℕ} (X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (cardLeF X Y).Realize v xs ↔ (xs X).card ≤ (xs Y).card := by
  simp only [cardLeF, BoundedFormula.realize_ex, zfSet_realize_isInjF, z0,
    Fin.snoc_last, Fin.snoc_castSucc, card_le_iff_exists_inj]
  constructor
  · rintro ⟨f, hfn, hinj⟩
    refine ⟨zfToFun hfn, fun x₁ x₂ heq => Subtype.ext ?_⟩
    have h₁ : ZFSet.pair x₁.1 (zfToFun hfn x₁).1 ∈ f :=
      (pair_mem_iff_zfToFun hfn x₁ _).mpr rfl
    have h₂ : ZFSet.pair x₂.1 (zfToFun hfn x₁).1 ∈ f := by
      rw [heq]; exact (pair_mem_iff_zfToFun hfn x₂ _).mpr rfl
    exact hinj x₁.1 x₁.2 x₂.1 x₂.2 (zfToFun hfn x₁).1 (zfToFun hfn x₁).2 h₁ h₂
  · rintro ⟨g, hg⟩
    refine ⟨zfGraph g, zfGraph_isFunc g, fun x₁ hx₁ x₂ hx₂ y _ h₁ h₂ => ?_⟩
    rcases (mem_zfGraph_iff g _).mp h₁ with ⟨a₁, ha₁⟩
    rcases (mem_zfGraph_iff g _).mp h₂ with ⟨a₂, ha₂⟩
    have hx₁_eq : x₁ = a₁.1 := (ZFSet.pair_inj.mp ha₁).1
    have hy₁_eq : y = (g a₁).1 := (ZFSet.pair_inj.mp ha₁).2
    have hx₂_eq : x₂ = a₂.1 := (ZFSet.pair_inj.mp ha₂).1
    have hy₂_eq : y = (g a₂).1 := (ZFSet.pair_inj.mp ha₂).2
    have hga : g a₁ = g a₂ := Subtype.ext (hy₁_eq.symm.trans hy₂_eq)
    rw [hx₁_eq, hx₂_eq, hg hga]

@[simp]
lemma zfSet_realize_cardEqF {n : ℕ} (X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (cardEqF X Y).Realize v xs ↔ (xs X).card = (xs Y).card := by
  simp only [cardEqF, BoundedFormula.realize_ex, zfSet_realize_isBijF, z0,
    Fin.snoc_last, Fin.snoc_castSucc, card_eq_iff_exists_bij]
  constructor
  · rintro ⟨f, hfn, hinj, hsurj⟩
    refine ⟨zfToFun hfn, fun x₁ x₂ heq => Subtype.ext ?_, fun y => ?_⟩
    · have h₁ : ZFSet.pair x₁.1 (zfToFun hfn x₁).1 ∈ f :=
        (pair_mem_iff_zfToFun hfn x₁ _).mpr rfl
      have h₂ : ZFSet.pair x₂.1 (zfToFun hfn x₁).1 ∈ f := by
        rw [heq]; exact (pair_mem_iff_zfToFun hfn x₂ _).mpr rfl
      exact hinj x₁.1 x₁.2 x₂.1 x₂.2 (zfToFun hfn x₁).1 (zfToFun hfn x₁).2 h₁ h₂
    · obtain ⟨x, hxX, hxy⟩ := hsurj y.1 y.2
      exact ⟨⟨x, hxX⟩, Subtype.ext ((pair_mem_iff_zfToFun hfn ⟨x, hxX⟩ y.1).mp hxy).symm⟩
  · rintro ⟨g, hinj, hsurj⟩
    refine ⟨zfGraph g, zfGraph_isFunc g, fun x₁ _ x₂ _ y _ h₁ h₂ => ?_, fun y hyY => ?_⟩
    · rcases (mem_zfGraph_iff g _).mp h₁ with ⟨a₁, ha₁⟩
      rcases (mem_zfGraph_iff g _).mp h₂ with ⟨a₂, ha₂⟩
      have hga : g a₁ = g a₂ :=
        Subtype.ext ((ZFSet.pair_inj.mp ha₁).2.symm.trans (ZFSet.pair_inj.mp ha₂).2)
      rw [(ZFSet.pair_inj.mp ha₁).1, (ZFSet.pair_inj.mp ha₂).1, hinj hga]
    · obtain ⟨x, hx⟩ := hsurj ⟨y, hyY⟩
      exact ⟨x.1, x.2, (mem_zfGraph_iff g _).mpr ⟨x, by rw [congrArg Subtype.val hx]⟩⟩

@[simp]
lemma zfSet_realize_cardLtF {n : ℕ} (X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (cardLtF X Y).Realize v xs ↔ (xs X).card < (xs Y).card := by
  simp [cardLtF, lt_iff_le_and_ne]

@[simp]
lemma zfSet_realize_isTransitiveF {n : ℕ} (x : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isTransitiveF x).Realize v xs ↔ (xs x).IsTransitive := by
  simp [isTransitiveF, ZFSet.IsTransitive, ZFSet.subset_def]

@[simp]
lemma zfSet_realize_isOrdinalF {n : ℕ} (x : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isOrdinalF x).Realize v xs ↔ (xs x).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_trichotomous]
  simp only [isOrdinalF, BoundedFormula.realize_inf, zfSet_realize_isTransitiveF,
    realize_ballF, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, realize_memF, realize_eqF, zfSet_mem_iff,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨⟨htrans, _⟩, _⟩, htrich⟩
    refine ⟨htrans, Std.trichotomous_of_rel_or_eq_or_rel_swap (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      rcases htrich a ha b hb with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h))⟩
  · rintro ⟨htrans, htrich⟩
    have hord : (xs x).IsOrdinal := ZFSet.isOrdinal_iff_trichotomous.mpr ⟨htrans, htrich⟩
    refine ⟨⟨⟨htrans, fun a _ => ZFSet.mem_irrefl a⟩,
      fun a _ b _ c hc ⟨hab, hbc⟩ => (hord.mem hc).mem_trans hab hbc⟩, fun a ha b hb => ?_⟩
    rcases ZFSet.IsOrdinal.mem_trichotomous (hord.mem ha) (hord.mem hb) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

@[simp]
lemma zfSet_realize_isLimitOrdF {n : ℕ} (x : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isLimitOrdF x).Realize v xs ↔ (xs x).IsOrdinal ∧ Order.IsSuccLimit (xs x).rank := by
  simp only [isLimitOrdF, BoundedFormula.realize_inf, zfSet_realize_isOrdinalF,
    BoundedFormula.realize_ex, realize_ballF, realize_bexF, realize_memF, zfSet_mem_iff,
    z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨hord, ⟨a, ha⟩⟩, hopen⟩
    refine ⟨hord, ⟨?_, ?_⟩⟩
    · rw [isMin_iff_eq_bot, Ordinal.bot_eq_zero]
      intro h0
      have hxe : xs x = ∅ := by
        rw [← hord.toZFSet_rank_eq, h0, Ordinal.toZFSet_zero]
      rw [hxe] at ha
      exact ZFSet.notMem_empty a ha
    · intro b hb
      have hb_lt : b < (xs x).rank := lt_of_le_of_ne hb.le hb.ne
      have hb_mem : b.toZFSet ∈ xs x := by
        rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hb_lt
      obtain ⟨c, hc, hbc⟩ := hopen b.toZFSet hb_mem
      have hc_ord : c.IsOrdinal := hord.mem hc
      have hlt₁ : b < c.rank := by
        rw [← Ordinal.rank_toZFSet b]
        exact (ZFSet.IsOrdinal.rank_lt_iff_mem (ZFSet.isOrdinal_toZFSet b) hc_ord).mpr hbc
      have hlt₂ : c.rank < (xs x).rank :=
        (ZFSet.IsOrdinal.rank_lt_iff_mem hc_ord hord).mpr hc
      exact not_lt_of_ge (hb.le_of_lt hlt₂) hlt₁
  · rintro ⟨hord, hlim⟩
    have hpos : 0 < (xs x).rank := by
      have hne : (xs x).rank ≠ 0 := by
        intro h0
        exact hlim.not_isMin (h0 ▸ isMin_bot)
      exact pos_iff_ne_zero.mpr hne
    refine ⟨⟨hord, ⟨(0 : Ordinal.{u}).toZFSet, ?_⟩⟩, ?_⟩
    · rw [← hord.toZFSet_rank_eq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hpos
    · intro a ha
      have ha_ord : a.IsOrdinal := hord.mem ha
      have ha_lt : a.rank < (xs x).rank :=
        (ZFSet.IsOrdinal.rank_lt_iff_mem ha_ord hord).mpr ha
      have hsucc_lt : a.rank + 1 < (xs x).rank := hlim.succ_lt ha_lt
      refine ⟨(a.rank + 1).toZFSet, ?_, ?_⟩
      · rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hsucc_lt
      · have hlt_a : a.rank < a.rank + 1 := Order.lt_succ a.rank
        have hmem_a : a.rank.toZFSet ∈ (a.rank + 1).toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt_a
        rwa [ha_ord.toZFSet_rank_eq] at hmem_a

@[simp]
lemma zfSet_realize_isOmegaF {n : ℕ} (w : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isOmegaF w).Realize v xs ↔ xs w = (ω : Ordinal.{u}).toZFSet := by
  simp only [isOmegaF, BoundedFormula.realize_inf, zfSet_realize_isLimitOrdF, realize_ballF,
    BoundedFormula.realize_not, zfSet_mem_iff, z0, Fin.snoc_last]
  constructor
  · rintro ⟨⟨hord, hlim⟩, hmin⟩
    rw [← hord.toZFSet_rank_eq]
    congr 1
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hmem : (ω : Ordinal.{u}).toZFSet ∈ xs w := by
        rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt
      exact hmin _ hmem ⟨ZFSet.isOrdinal_toZFSet ω, by
        rw [Ordinal.rank_toZFSet]; exact Ordinal.isSuccLimit_omega0⟩
    · exact Ordinal.omega0_le_of_isSuccLimit hlim
  · intro hw
    rw [hw]
    refine ⟨⟨ZFSet.isOrdinal_toZFSet ω, by
      rw [Ordinal.rank_toZFSet]; exact Ordinal.isSuccLimit_omega0⟩, ?_⟩
    intro a ha ⟨ha_ord, ha_lim⟩
    have hlt : a.rank < ω := by
      rw [← Ordinal.rank_toZFSet (ω : Ordinal.{u})]
      exact (ZFSet.IsOrdinal.rank_lt_iff_mem ha_ord (ZFSet.isOrdinal_toZFSet ω)).mpr ha
    exact not_le_of_gt hlt (Ordinal.omega0_le_of_isSuccLimit ha_lim)

@[simp]
lemma zfSet_realize_isFiniteF {n : ℕ} (A : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFiniteF A).Realize v xs ↔ (xs A).card < ℵ₀ := by
  simp only [isFiniteF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_isOmegaF, realize_bexF, zfSet_realize_cardEqF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨_, rfl, k, hk, hcard⟩
    rw [Ordinal.mem_toZFSet_iff] at hk
    rcases hk with ⟨a, ha, rfl⟩
    rw [hcard, Ordinal.card_toZFSet]
    exact Ordinal.card_lt_aleph0.mpr ha
  · intro hlt
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt
    refine ⟨(ω : Ordinal.{u}).toZFSet, rfl, (m : Ordinal.{u}).toZFSet, ?_, ?_⟩
    · rw [Ordinal.toZFSet_mem_toZFSet_iff]
      exact Ordinal.natCast_lt_omega0 m
    · rw [hm, Ordinal.card_toZFSet, Ordinal.card_nat]

@[simp]
lemma zfSet_realize_isInfiniteF {n : ℕ} (Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isInfiniteF Y).Realize v xs ↔ ℵ₀ ≤ (xs Y).card := by
  simp [isInfiniteF]

@[simp]
lemma zfSet_realize_isCardinalF {n : ℕ} (k : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isCardinalF k).Realize v xs ↔ (xs k).IsOrdinal ∧ (xs k).rank.IsInitial := by
  simp only [isCardinalF, BoundedFormula.realize_inf, zfSet_realize_isOrdinalF,
    realize_ballF, BoundedFormula.realize_not, zfSet_realize_cardEqF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hord, hinit⟩
    refine ⟨hord, ?_⟩
    rw [Ordinal.IsInitial]
    apply le_antisymm (Cardinal.ord_card_le _)
    by_contra hlt
    push Not at hlt
    have hmem : (xs k).rank.card.ord.toZFSet ∈ xs k := by
      have h1 : (xs k).rank.card.ord.toZFSet ∈ (xs k).rank.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      rwa [hord.toZFSet_rank_eq] at h1
    apply hinit _ hmem
    rw [Ordinal.card_toZFSet, Cardinal.card_ord]
    have h2 : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    exact h2.symm
  · rintro ⟨hord, hinit⟩
    refine ⟨hord, fun a ha hcard => ?_⟩
    have ha_ord : a.IsOrdinal := hord.mem ha
    have hlt : a.rank < (xs k).rank :=
      (ZFSet.IsOrdinal.rank_lt_iff_mem ha_ord hord).mpr ha
    have hcard_a : a.card = a.rank.card := by
      conv_lhs => rw [← ha_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hcard_k : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hc_eq : a.rank.card = (xs k).rank.card := by rw [← hcard_a, hcard, hcard_k]
    have hle : (xs k).rank ≤ a.rank := by
      rw [← hinit.ord_card, ← hc_eq]
      exact Cardinal.ord_card_le a.rank
    exact not_lt_of_ge hle hlt

@[simp]
lemma zfSet_realize_isInfCardinalF {n : ℕ} (k : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isInfCardinalF k).Realize v xs ↔
      (xs k).IsOrdinal ∧ (xs k).rank.IsInitial ∧ ℵ₀ ≤ (xs k).card := by
  simp only [isInfCardinalF, BoundedFormula.realize_inf, zfSet_realize_isCardinalF,
    BoundedFormula.realize_ex, zfSet_realize_isOmegaF, realize_subF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨hord, hinit⟩, _, rfl, hsub⟩
    refine ⟨hord, hinit, ?_⟩
    have hle : (ω : Ordinal.{u}).toZFSet.card ≤ (xs k).card := ZFSet.card_mono hsub
    simpa [Ordinal.card_toZFSet] using hle
  · rintro ⟨hord, hinit, hinf⟩
    refine ⟨⟨hord, hinit⟩, (ω : Ordinal.{u}).toZFSet, rfl, ?_⟩
    have hle : ω ≤ (xs k).rank := by
      have hcard_k : (xs k).card = (xs k).rank.card := by
        conv_lhs => rw [← hord.toZFSet_rank_eq]
        exact Ordinal.card_toZFSet _
      have hcard : ℵ₀ ≤ (xs k).rank.card := hcard_k ▸ hinf
      calc ω = (ℵ₀ : Cardinal.{u}).ord := Cardinal.ord_aleph0.symm
        _ ≤ (xs k).rank.card.ord := Cardinal.ord_le_ord.mpr hcard
        _ ≤ (xs k).rank := Cardinal.ord_card_le _
    have hsub : (ω : Ordinal.{u}).toZFSet ⊆ (xs k).rank.toZFSet :=
      Ordinal.toZFSet_subset_toZFSet_iff.mpr hle
    rw [hord.toZFSet_rank_eq] at hsub
    exact fun z hz => hsub hz

@[simp]
lemma zfSet_realize_isSuccCardF {n : ℕ} (s k : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isSuccCardF s k).Realize v xs ↔
      (xs s).IsOrdinal ∧ (xs k).IsOrdinal ∧ (xs s).rank.IsInitial ∧ (xs k).rank.IsInitial ∧
      (xs s).card = Order.succ (xs k).card := by
  simp only [isSuccCardF, BoundedFormula.realize_inf, zfSet_realize_isCardinalF,
    realize_memF, realize_ballF, BoundedFormula.realize_imp, realize_subF, zfSet_mem_iff,
    z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨⟨⟨hs_ord, hs_init⟩, ⟨hk_ord, hk_init⟩⟩, hks⟩, hmin⟩
    refine ⟨hs_ord, hk_ord, hs_init, hk_init, ?_⟩
    have hs_card : (xs s).card = (xs s).rank.card := by
      conv_lhs => rw [← hs_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hk_card : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hk_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hlt_rk : (xs k).rank < (xs s).rank :=
      (ZFSet.IsOrdinal.rank_lt_iff_mem hk_ord hs_ord).mpr hks
    have hlt_c : (xs k).card < (xs s).card := by
      rw [hs_card, hk_card]
      exact (hs_init.card_lt_card).mpr hlt_rk
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hsucc_lt : (Order.succ (xs k).card).ord < (xs s).rank := by
        rw [← hs_init.ord_card, ← hs_card]
        exact Cardinal.ord_lt_ord.mpr hgt
      have hmem : (Order.succ (xs k).card).ord.toZFSet ∈ xs s := by
        have h1 : (Order.succ (xs k).card).ord.toZFSet ∈ (xs s).rank.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hsucc_lt
        rwa [hs_ord.toZFSet_rank_eq] at h1
      have hsub := hmin _ hmem ⟨ZFSet.isOrdinal_toZFSet _, by
        rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_ord _⟩
      have hle_c : Order.succ (xs k).card ≤ (xs k).card := by
        have h1 := ZFSet.card_mono hsub
        simp [Ordinal.card_toZFSet] at h1
      exact not_lt_of_ge hle_c (Order.lt_succ _)
    · exact Order.succ_le_of_lt hlt_c
  · rintro ⟨hs_ord, hk_ord, hs_init, hk_init, hsucc⟩
    have hs_card : (xs s).card = (xs s).rank.card := by
      conv_lhs => rw [← hs_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    have hk_card : (xs k).card = (xs k).rank.card := by
      conv_lhs => rw [← hk_ord.toZFSet_rank_eq]
      exact Ordinal.card_toZFSet _
    refine ⟨⟨⟨⟨hs_ord, hs_init⟩, ⟨hk_ord, hk_init⟩⟩, ?_⟩, ?_⟩
    · rw [← ZFSet.IsOrdinal.rank_lt_iff_mem hk_ord hs_ord]
      rw [← hs_init.card_lt_card, ← hs_card, ← hk_card, hsucc]
      exact Order.lt_succ _
    · intro c hcs ⟨hc_ord, hc_init⟩
      have hlt_rk : c.rank < (xs s).rank :=
        (ZFSet.IsOrdinal.rank_lt_iff_mem hc_ord hs_ord).mpr hcs
      have hlt_c : c.rank.card < (xs s).card := by
        rw [hs_card]; exact (hs_init.card_lt_card).mpr hlt_rk
      rw [hsucc] at hlt_c
      have hle_c : c.rank.card ≤ (xs k).rank.card := by
        rw [← hk_card]; exact Order.le_of_lt_succ hlt_c
      have hle_rk : c.rank ≤ (xs k).rank := by
        rw [← hc_init.ord_card, ← hk_init.ord_card]
        exact Cardinal.ord_le_ord.mpr hle_c
      exact (ZFSet.IsOrdinal.rank_le_iff_subset hc_ord hk_ord).mp hle_rk

@[simp]

lemma zfSet_realize_isFinSubF {n : ℕ} (P X : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFinSubF P X).Realize v xs ↔
      ∀ A : ZFSet.{u}, A ∈ xs P ↔ A ⊆ xs X ∧ A.card < ℵ₀ := by
  simp [isFinSubF, ZFSet.subset_def]

/-! ### 3. `ZFSet.{u}` Models All Axioms of `ZFC` -/

lemma zfSet_models_axExt : ZFSet.{u} ⊨ axExt := by
  simp only [axExt, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_subF, realize_eqF,
    zfSet_mem_iff, z0, z1, Fin.snoc_last, Fin.snoc_castSucc]
  intro x y ⟨hxy, hyx⟩
  ext z
  exact ⟨hxy z, hyx z⟩

lemma zfSet_models_axEmpty : ZFSet.{u} ⊨ axEmpty := by
  simp only [axEmpty, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_emptyF, zfSet_mem_iff, z0, Fin.snoc_last]
  exact ⟨∅, fun a => ZFSet.notMem_empty a⟩

lemma zfSet_models_axPair : ZFSet.{u} ⊨ axPair := by
  simp only [axPair, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, realize_pairF, zfSet_mem_iff, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc]
  intro a b
  exact ⟨{a, b}, fun z => ZFSet.mem_pair⟩

lemma zfSet_models_axUnion : ZFSet.{u} ⊨ axUnion := by
  simp only [axUnion, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_memF, realize_bexF,
    zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro x
  exact ⟨ZFSet.sUnion x, fun z => ZFSet.mem_sUnion⟩

lemma zfSet_models_axPower : ZFSet.{u} ⊨ axPower := by
  simp only [axPower, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, realize_memF, realize_subF,
    zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  intro x
  exact ⟨ZFSet.powerset x, fun y => ZFSet.mem_powerset.trans ZFSet.subset_def⟩

lemma zfSet_models_axInf : ZFSet.{u} ⊨ axInf := by
  simp only [axInf, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_ballF, realize_emptyF, realize_isSuccOrdF,
    realize_memF, zfSet_mem_iff, z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨ZFSet.omega, ⟨∅, fun a => ZFSet.notMem_empty a, ZFSet.omega_zero⟩, ?_⟩
  intro x hx
  refine ⟨insert x x, ?_, ZFSet.omega_succ hx⟩
  intro z
  rw [ZFSet.mem_insert_iff, or_comm]

lemma zfSet_models_axReg : ZFSet.{u} ⊨ axReg := by
  simp only [axReg, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_bexF,
    BoundedFormula.realize_not, realize_memF, zfSet_mem_iff, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc]
  intro x ⟨y₀, hy₀⟩
  have hne : x ≠ ∅ := by
    intro h; subst h; exact ZFSet.notMem_empty y₀ hy₀
  obtain ⟨y, hyx, hdisj⟩ := ZFSet.regularity x hne
  refine ⟨y, hyx, fun z hzy hzx => ?_⟩
  have hmem : z ∈ x ∩ y := ZFSet.mem_inter.mpr ⟨hzx, hzy⟩
  rw [hdisj] at hmem
  exact ZFSet.notMem_empty z hmem

lemma zfSet_models_axChoice : ZFSet.{u} ⊨ axChoice := by
  classical
  simp only [axChoice, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_ballF, realize_bexF, zfSet_realize_opairF, zfSet_realize_memOpairF,
    realize_memF, realize_eqF, zfSet_mem_iff, z0, z1, z2, z3,
    Fin.snoc_last, Fin.snoc_castSucc]
  intro F hFne
  let ch : ZFSet.{u} → ZFSet.{u} := fun A =>
    if h : ∃ y, y ∈ A then Classical.choose h else ∅
  have hch_mem : ∀ A, A ∈ F → ch A ∈ A := by
    intro A hAF
    have hex : ∃ y, y ∈ A := hFne A hAF
    dsimp only [ch]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let f : ZFSet.{u} := ZFSet.range fun i : F.out.Type =>
    ZFSet.pair (ZFSet.mk (F.out.Func i)) (ch (ZFSet.mk (F.out.Func i)))
  have hf_mem : ∀ p : ZFSet.{u}, p ∈ f ↔ ∃ A ∈ F, p = ZFSet.pair A (ch A) := by
    intro p
    simp only [f, ZFSet.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ZFSet.mk (F.out.Func i), zfSet_mk_func_mem F i, rfl⟩
    · rintro ⟨A, hAF, rfl⟩
      rw [← ZFSet.mk_out F, ← ZFSet.mk_out A, ZFSet.mk_mem_iff] at hAF
      rcases hAF with ⟨i, hi⟩
      have heq : ZFSet.mk (F.out.Func i) = A := by
        rw [← ZFSet.mk_out A]
        exact ZFSet.sound hi.symm
      exact ⟨i, by rw [heq]⟩
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro A hAF
    refine ⟨ch A, hch_mem A hAF, (hf_mem _).mpr ⟨A, hAF, rfl⟩⟩
  · intro p hpf
    rcases (hf_mem p).mp hpf with ⟨A, hAF, rfl⟩
    exact ⟨A, hAF, ch A, hch_mem A hAF, rfl⟩
  · intro A _ y₁ y₂ ⟨h₁, h₂⟩
    rcases (hf_mem _).mp h₁ with ⟨A₁, _, heq₁⟩
    rcases (hf_mem _).mp h₂ with ⟨A₂, _, heq₂⟩
    have hA₁ : A = A₁ := (ZFSet.pair_inj.mp heq₁).1
    have hA₂ : A = A₂ := (ZFSet.pair_inj.mp heq₂).1
    have hy₁ : y₁ = ch A₁ := (ZFSet.pair_inj.mp heq₁).2
    have hy₂ : y₂ = ch A₂ := (ZFSet.pair_inj.mp heq₂).2
    rw [hy₁, hy₂, ← hA₁, ← hA₂]

lemma zfSet_models_axSep (n : ℕ) (φ : L_ZFC.Formula (Fin (n + 1))) :
    ZFSet.{u} ⊨ axSep n φ := by
  rw [axSep, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memF, realize_substVars, zfSet_mem_iff, z0, z1, z2]
  intro ps A
  let P : ZFSet.{u} → Prop := fun x =>
    φ.Realize (fun i : Fin (n + 1) => if h : i.1 < n then ps ⟨i.1, h⟩ else x)
  refine ⟨A.sep P, fun x => ?_⟩
  have hfun : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x ∘
      fun i : Fin (n + 1) =>
        if h : i.1 < n then (⟨i.1, by omega⟩ : Fin (n + 3)) else ⟨n + 2, by omega⟩) =
      (fun i : Fin (n + 1) => if h : i.1 < n then ps ⟨i.1, h⟩ else x) := by
    funext i
    dsimp only [Function.comp]
    split_ifs with h
    · simp only [Fin.snoc]
      have h1 : i.1 < n + 2 := by omega
      have h2 : i.1 < n + 1 := by omega
      simp [h1, h2, h]
      rfl
    · simp only [Fin.snoc]
      simp
  have hmemA : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x : Fin (n + 3) → ZFSet.{u}) z2 = A := by
    simp [z2]
  have hmemB : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x : Fin (n + 3) → ZFSet.{u}) z1 = A.sep P := by
    simp [z1]
  have hmemX : (Fin.snoc (Fin.snoc (Fin.snoc ps A) (A.sep P)) x : Fin (n + 3) → ZFSet.{u}) z0 = x := by
    simp [z0]
  rw [hmemA, hmemB, hmemX, hfun]
  exact ZFSet.mem_sep

lemma zfSet_models_axRep (n : ℕ) (φ : L_ZFC.Formula (Fin (n + 2))) :
    ZFSet.{u} ⊨ axRep n φ := by
  rw [axRep, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_ballF, realize_bexF,
    realize_memF, realize_eqF, realize_substVars, zfSet_mem_iff, z0, z1, z2]
  intro ps A hfunc
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun x y =>
    φ.Realize (fun i : Fin (n + 2) =>
      if h : i.1 < n then ps ⟨i.1, h⟩ else if i.1 = n then x else y)
  have hR_eq : ∀ (B x y : ZFSet.{u}),
      φ.Realize (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y) x ∘
        fun i : Fin (n + 2) =>
          if h : i.1 < n then (⟨i.1, by omega⟩ : Fin (n + 4))
          else if h2 : i.1 = n then ⟨n + 3, by omega⟩ else ⟨n + 2, by omega⟩) ↔ R x y := by
    intro B x y
    apply Iff.of_eq
    congr 1
    funext i
    dsimp only [Function.comp]
    split_ifs with h h2
    · simp only [Fin.snoc]
      have h1 : i.1 < n + 3 := by omega
      have h3 : i.1 < n + 2 := by omega
      have h4 : i.1 < n + 1 := by omega
      simp [h1, h3, h4, h]
      rfl
    · simp only [Fin.snoc]
      simp
    · simp only [Fin.snoc]
      have h3 : n + 2 < n + 3 := by omega
      simp [h3]
  let Dom := {i : A.out.Type // ∃ y : ZFSet.{u}, R (ZFSet.mk (A.out.Func i)) y}
  let B : ZFSet.{u} := ZFSet.range fun d : Dom => Classical.choose d.2
  refine ⟨B, fun y => ?_⟩
  have hB_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → ZFSet.{u}) z1 = B := by
    simp [z1]
  have hy_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → ZFSet.{u}) z0 = y := by
    simp [z0]
  have hA_eq : (Fin.snoc (Fin.snoc (Fin.snoc ps A) B) y : Fin (n + 3) → ZFSet.{u}) z2 = A := by
    simp [z2]
  rw [hB_eq, hy_eq, hA_eq]
  simp_rw [hR_eq]
  have hR_func : ∀ x ∈ A, ∀ y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂ := by
    intro x hx y₁ y₂ h₁ h₂
    have hstep := hfunc x (by simpa [z0] using hx) y₁ y₂
    have heq₁ : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ ∘
        fun i : Fin (n + 2) =>
          if h : i.1 < n then (⟨i.1, by omega⟩ : Fin (n + 4))
          else if h2 : i.1 = n then ⟨n + 1, by omega⟩ else ⟨n + 2, by omega⟩) =
        (fun i : Fin (n + 2) =>
          if h : i.1 < n then ps ⟨i.1, h⟩ else if i.1 = n then x else y₁) := by
      funext i
      dsimp only [Function.comp]
      split_ifs with h h2
      · simp only [Fin.snoc]
        have h1' : i.1 < n + 3 := by omega
        have h2' : i.1 < n + 2 := by omega
        have h3' : i.1 < n + 1 := by omega
        simp [h1', h2', h3', h]
        rfl
      · simp only [Fin.snoc]
        have h1' : n + 1 < n + 3 := by omega
        have h2' : n + 1 < n + 2 := by omega
        simp [h1', h2']
      · simp only [Fin.snoc]
        have h1' : n + 2 < n + 3 := by omega
        simp [h1']
    have heq₂ : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ ∘
        fun i : Fin (n + 2) =>
          if h : i.1 < n then (⟨i.1, by omega⟩ : Fin (n + 4))
          else if h2 : i.1 = n then ⟨n + 1, by omega⟩ else ⟨n + 3, by omega⟩) =
        (fun i : Fin (n + 2) =>
          if h : i.1 < n then ps ⟨i.1, h⟩ else if i.1 = n then x else y₂) := by
      funext i
      dsimp only [Function.comp]
      split_ifs with h h2
      · simp only [Fin.snoc]
        have h1' : i.1 < n + 3 := by omega
        have h2' : i.1 < n + 2 := by omega
        have h3' : i.1 < n + 1 := by omega
        simp [h1', h2', h3', h]
        rfl
      · simp only [Fin.snoc]
        have h1' : n + 1 < n + 3 := by omega
        have h2' : n + 1 < n + 2 := by omega
        simp [h1', h2']
      · simp only [Fin.snoc]
        simp
    rw [heq₁, heq₂] at hstep
    have hy1_eq : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ :
        Fin (n + 4) → ZFSet.{u}) z1 = y₁ := by simp [z1]
    have hy2_eq : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps A) x) y₁) y₂ :
        Fin (n + 4) → ZFSet.{u}) z0 = y₂ := by simp [z0]
    rw [hy1_eq, hy2_eq] at hstep
    exact hstep ⟨h₁, h₂⟩
  simp only [B, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨i, hex⟩, rfl⟩
    exact ⟨ZFSet.mk (A.out.Func i), zfSet_mk_func_mem A i, Classical.choose_spec hex⟩
  · rintro ⟨x, hxA, hRxy⟩
    have hxA' := hxA
    rw [← ZFSet.mk_out A, ← ZFSet.mk_out x, ZFSet.mk_mem_iff] at hxA'
    rcases hxA' with ⟨i, hi⟩
    have heq : ZFSet.mk (A.out.Func i) = x := by
      rw [← ZFSet.mk_out x]
      exact ZFSet.sound hi.symm
    have hex : ∃ z, R (ZFSet.mk (A.out.Func i)) z := ⟨y, heq ▸ hRxy⟩
    refine ⟨⟨i, hex⟩, ?_⟩
    exact hR_func x hxA (Classical.choose hex) y (heq ▸ Classical.choose_spec hex) hRxy

/-- Mathlib's `ZFSet.{u}` is a model of the first-order theory `ZFC`. -/
instance zfSet_models_ZFC : ZFSet.{u} ⊨ ZFC := by
  rw [Theory.model_iff]
  intro ψ hψ
  simp only [ZFC, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hψ
  rcases hψ with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨n, φ, rfl⟩) | ⟨n, φ, rfl⟩
  · exact zfSet_models_axExt
  · exact zfSet_models_axEmpty
  · exact zfSet_models_axPair
  · exact zfSet_models_axUnion
  · exact zfSet_models_axPower
  · exact zfSet_models_axInf
  · exact zfSet_models_axReg
  · exact zfSet_models_axChoice
  · exact zfSet_models_axSep n φ
  · exact zfSet_models_axRep n φ

/-- Unconditional consistency of `ZFC` witnessed by `ZFSet.{0}`. -/
theorem ZFC_consistent : Consistent ZFC :=
  consistent_of_model ZFC ZFSet.{0}

/-- Existence of a countable model of `ZFC` in `Type 0`. -/
theorem exists_countable_ZFC_model :
    ∃ (M : Type 0) (_ : L_ZFC.Structure M), Nonempty M ∧ Countable M ∧ M ⊨ ZFC :=
  exists_countable_model_of_consistent Set.Subset.rfl ZFC_consistent

/-! ### 4. Faithfulness of `CH_sentence` in `ZFSet.{0}` -/

lemma zfSet_realize_isPowerSetF {n : ℕ} (P X : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isPowerSetF P X).Realize v xs ↔ xs P = ZFSet.powerset (xs X) := by
  simp only [isPowerSetF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, realize_subF, z0, Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff]
  constructor
  · intro h; ext z; rw [ZFSet.mem_powerset]; exact h z
  · intro h z; rw [h, ZFSet.mem_powerset]; rfl

lemma zfSet_realize_isProdF {n : ℕ} (P X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isProdF P X Y).Realize v xs ↔ xs P = ZFSet.prod (xs X) (xs Y) := by
  simp only [isProdF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, realize_bexF, zfSet_realize_opairF, z0, z1, z2,
    Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff]
  constructor
  · intro h; ext p; rw [ZFSet.mem_prod]; exact h p
  · intro h p; rw [h, ZFSet.mem_prod]

lemma zfSet_realize_isFuncSpaceF {n : ℕ} (F X Y : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (isFuncSpaceF F X Y).Realize v xs ↔
      ∀ f : ZFSet.{u}, f ∈ xs F ↔ ZFSet.IsFunc (xs X) (xs Y) f := by
  simp only [isFuncSpaceF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memF, zfSet_realize_isFuncF, z0, Fin.snoc_last, Fin.snoc_castSucc, zfSet_mem_iff]

lemma zfSet_realize_binOpAppF {n : ℕ} (op a b c : Fin n) (v : Empty → ZFSet.{u})
    (xs : Fin n → ZFSet.{u}) :
    (binOpAppF op a b c).Realize v xs ↔
      ZFSet.pair (ZFSet.pair (xs a) (xs b)) (xs c) ∈ xs op := by
  simp only [binOpAppF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    zfSet_realize_opairF, zfSet_realize_memOpairF, z0, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨p, rfl, hp⟩; exact hp
  · intro h; exact ⟨ZFSet.pair (xs a) (xs b), rfl, h⟩

/-- Helper: cardinality of `𝒫((ω : Ordinal.{0}).toZFSet)` equals `𝔠`. -/
private lemma zfSet_card_powerset_omega :
    (ZFSet.powerset (ω : Ordinal.{0}).toZFSet).card = Cardinal.continuum := by
  rw [ZFSet.card_powerset, Ordinal.card_toZFSet, Ordinal.card_omega0, Cardinal.two_power_aleph0]

private lemma order_succ_aleph0_eq_aleph1 :
    Order.succ (ℵ₀ : Cardinal.{0}) = Cardinal.aleph 1 :=
  le_antisymm (Order.succ_le_of_lt Cardinal.aleph0_lt_aleph_one)
    (Cardinal.aleph_one_le_iff.mpr (Order.lt_succ _))

/-- **Faithfulness of `CH_sentence`**: `(ZFSet.{0} ⊨ CH_sentence) ↔ ContinuumHypothesis`. -/
theorem CH_sentence_faithful :
    (ZFSet.{0} ⊨ CH_sentence) ↔ ContinuumHypothesis := by
  simp only [CH_sentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, zfSet_realize_isOmegaF,
    zfSet_realize_isPowerSetF, zfSet_realize_isSuccCardF, zfSet_realize_cardEqF,
    z0, z1, z2, Fin.snoc_last, Fin.snoc_castSucc]
  have hω_card : ((ω : Ordinal.{0}).toZFSet).card = ℵ₀ := by
    rw [Ordinal.card_toZFSet, Ordinal.card_omega0]
  have hω1_card : (Cardinal.aleph (1 : Ordinal.{0})).ord.toZFSet.card = Cardinal.aleph 1 := by
    rw [Ordinal.card_toZFSet, Cardinal.card_ord]
  constructor
  · intro h
    have hres := h (ω : Ordinal.{0}).toZFSet (ZFSet.powerset (ω : Ordinal.{0}).toZFSet)
      (Cardinal.aleph (1 : Ordinal.{0})).ord.toZFSet
      ⟨⟨rfl, rfl⟩,
       ZFSet.isOrdinal_toZFSet _, ZFSet.isOrdinal_toZFSet _,
       by rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_ord _,
       by rw [Ordinal.rank_toZFSet]; exact Ordinal.isInitial_omega0,
       by rw [hω1_card, hω_card, order_succ_aleph0_eq_aleph1]⟩
    rw [zfSet_card_powerset_omega, hω1_card] at hres
    exact hres
  · intro hCH w P ω1 ⟨⟨hw, hP⟩, _, _, _, _, hsucc⟩
    subst hw; subst hP
    rw [zfSet_card_powerset_omega, hsucc, hω_card, order_succ_aleph0_eq_aleph1]
    exact hCH

end L_ZFC
end ZFCForcing
