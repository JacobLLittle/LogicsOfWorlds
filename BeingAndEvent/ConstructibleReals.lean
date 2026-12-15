/-
Being and Event, Meditation 29 §3 (p. 303): "The classic sets of active mathematics
(whole numbers, real and complex numbers, functional spaces, etc.) are all
constructible."

Is this a theorem? Gödel proved that `L` is a model of ZFC in which every set is
constructible. He did not prove that the sets of ordinary mathematics are
constructible *in `V`*, and for the real numbers they are not, unless one adds the
axiom `V = L`: the continuum hypothesis gives the cleanest test.

* `CH_of_reals_constructible`: **if every real (every subset of `ω`) of a model `N`
  of ZFC is constructible in `N`, then `N ⊨ CH`.** Gödel's argument, relativized.
  `L ⊨ CH` (the library's `LModel_models_CH`) gives, inside `L`, a bijection from the
  reals of `L` onto `ω₁^L`. It is still a bijection in `N`. If every real of `N` is
  constructible, the reals of `L` are the reals of `N`; and `ω₁^L ⊆ ω₁^N`, because
  every ordinal below `ω₁^L` is countable in `L`, hence in `N`. Cantor's theorem gives
  the other inequality.
* `cohen_extension_has_nonconstructible_real`: **in the Cohen extension `S(♀)` of
  Meditation 36 there is a real that is not constructible**, since `S(♀) ⊨ ¬CH`
  (`cohen_models_not_CH`). So p. 303 is false for the very situation that
  Meditation 36 builds, and it is not a theorem of ZFC (it would give `CH` as a
  theorem, and `ZFC + ¬CH` has a model).

The proof needs what the vendored library does not state: the constructible universe
of `N`, a transitive class, computes the pairs, unions, functions, injections,
ordinals and `ω` of `N` correctly (`val_opairM`, `val_sUnionM`, `val_isInjM`,
`isOrdinalM_val_iff`, `val_omegaM`). These transfer lemmas are the second part of the
file; `val_sUnionM` is Badiou's own example of an absolute operation (pp. 302–303) and
`isCardinalM_L_of_isCardinalM` is the true direction of p. 307, "the concept of
cardinal, in contrast to that of ordinal, is not absolute". The note is in
`paper/notes/constructible.md`.
-/
import ZFCForcing.Constructible.CH
import ZFCForcing.Cohen.CohenForcing

namespace BeingAndEvent
namespace Constructibility

open FirstOrder FirstOrder.Language
open ZFCForcing ZFCForcing.L_ZFC ZFCForcing.Model ZFCForcing.Constructible
open ZFCForcing.Forcing ZFCForcing.Cohen

/-! ### 1. Cardinals below `ω₁` (any model) -/

section Cardinals

variable {P : Type*} [L_ZFC.Structure P] [P ⊨ ZFC]

/-- An ordinal below `ω₁` is countable. -/
lemma cardLeM_omega_of_mem_succCardM {α : P} (hα : α ∈ₘ succCardM (omegaM P)) :
    CardLeM α (omegaM P) := by
  have hspec := succCardM_spec (omegaM_isCardinal (M := P))
  have hαord : IsOrdinalM α := isOrdinalM_mem hspec.1.1 hα
  have hc : cardM α ∈ₘ succCardM (omegaM P) := by
    rcases (ord_sub_iff (cardM_isCardinal α).1 hαord).mp (cardM_sub_ord hαord) with h | h
    · exact hspec.1.1.1 α hα _ h
    · rw [h]; exact hα
  have hsub : cardM α ⊆ₘ omegaM P := hspec.2.2.2 _ hc (cardM_isCardinal α)
  exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq α)))
    (cardLeM_of_subM hsub)

/-- An ordinal that injects into `ω` lies below `ω₁`. -/
lemma mem_succCardM_of_cardLeM {α : P} (hα : IsOrdinalM α) (hle : CardLeM α (omegaM P)) :
    α ∈ₘ succCardM (omegaM P) := by
  have hspec := succCardM_spec (omegaM_isCardinal (M := P))
  rcases ord_trichotomy hα hspec.1.1 with h | h | h
  · exact h
  · subst h
    exact (not_cardLeM_of_ord_lt hspec.1 hspec.2.2.1 hle).elim
  · exact (not_cardLeM_of_ord_lt hspec.1 hspec.2.2.1
      (cardLeM_trans (cardLeM_of_subM (hα.1 _ h)) hle)).elim

/-- `ω` is the only limit ordinal all of whose members are not limit ordinals. -/
lemma eq_omegaM_of {x : P} (hlim : IsLimitOrdM x) (hmin : ∀ u : P, u ∈ₘ x → ¬ IsLimitOrdM u) :
    x = omegaM P := by
  rcases ord_trichotomy hlim.1 (omegaM_isOrdinal (M := P)) with hlt | heq | hgt
  · exact (omegaM_minimal hlt hlim).elim
  · exact heq
  · exact (hmin (omegaM P) hgt omegaM_isLimitOrd).elim

end Cardinals

/-! ### 2. The constructible universe computes pairs, functions and `ω` correctly -/

section Transfer

variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

local instance instLModelZFC : LModel N ⊨ ZFC := LModel_models_ZFC

/-- A member of a constructible set, taken as a constructible set. -/
def liftMem (A : LModel N) {z : N} (hz : z ∈ₘ A.val) : LModel N := ⟨z, InL_trans A.property hz⟩

@[simp] lemma liftMem_val (A : LModel N) {z : N} (hz : z ∈ₘ A.val) : (liftMem A hz).val = z := rfl

lemma val_pairM (a b : LModel N) : (pairM a b).val = pairM a.val b.val := by
  refine extM fun z => ?_
  rw [mem_pairM]
  constructor
  · intro hz
    have h1 : liftMem (pairM a b) hz ∈ₘ pairM a b := hz
    rcases mem_pairM.mp h1 with h2 | h2
    · exact Or.inl (congrArg Subtype.val h2)
    · exact Or.inr (congrArg Subtype.val h2)
  · rintro (rfl | rfl)
    · exact (LModel_mem_iff _ _).mp ((mem_pairM (M := LModel N)).mpr (Or.inl rfl))
    · exact (LModel_mem_iff _ _).mp ((mem_pairM (M := LModel N)).mpr (Or.inr rfl))

lemma val_singM (a : LModel N) : (singM a).val = singM a.val := val_pairM a a

lemma val_opairM (a b : LModel N) : (opairM a b).val = opairM a.val b.val := by
  unfold opairM
  rw [val_pairM, val_singM, val_pairM]

/-- **Union is absolute** (pp. 302–303): "if one has `L(a)` then `⋃a = (⋃a)^L`: the
union (in the general sense) of a constructible `a` is the same thing, the same being,
as union in the constructible sense." -/
lemma val_sUnionM (a : LModel N) : (sUnionM a).val = sUnionM a.val := by
  refine extM fun z => ?_
  rw [mem_sUnionM]
  constructor
  · intro hz
    obtain ⟨y, hy, hzy⟩ := mem_sUnionM.mp (show liftMem (sUnionM a) hz ∈ₘ sUnionM a from hz)
    exact ⟨y.val, hy, hzy⟩
  · rintro ⟨y, hy, hzy⟩
    exact (LModel_mem_iff _ _).mp (mem_sUnionM.mpr
      ⟨liftMem a hy, hy, show liftMem (liftMem a hy) hzy ∈ₘ liftMem a hy from hzy⟩)

/-- `IsFuncM` goes down from `LModel N` to `N`. -/
lemma val_isFuncM {f X Y : LModel N} (h : IsFuncM f X Y) : IsFuncM f.val X.val Y.val := by
  refine ⟨fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := mem_prodM.mp (h.1 (liftMem f hp) hp)
    exact mem_prodM.mpr ⟨a.val, ha, b.val, hb,
      (congrArg Subtype.val hab).trans (val_opairM a b)⟩
  · obtain ⟨b, hb, hab, huniq⟩ := h.2 (liftMem X ha) ha
    refine ⟨b.val, hb, ?_, fun b' hb' => ?_⟩
    · have h1 : (opairM (liftMem X ha) b).val ∈ₘ f.val := hab
      rwa [val_opairM] at h1
    · have hL : InL (opairM a b') := InL_trans f.property hb'
      have hb'L : InL b' :=
        InL_trans (InL_trans hL (show pairM a b' ∈ₘ opairM a b' from
          mem_pairM.mpr (Or.inr rfl))) (mem_pairM.mpr (Or.inr rfl))
      have hmem : opairM (liftMem X ha) ⟨b', hb'L⟩ ∈ₘ f := by
        change (opairM (liftMem X ha) ⟨b', hb'L⟩).val ∈ₘ f.val
        rw [val_opairM]
        exact hb'
      exact congrArg Subtype.val (huniq ⟨b', hb'L⟩ hmem)

/-- Application agrees. -/
lemma val_appM {f X Y a : LModel N} (hf : IsFuncM f X Y) (ha : a ∈ₘ X) :
    (f ⬝ₘ a).val = f.val ⬝ₘ a.val := by
  obtain ⟨b, hb, hab, -⟩ := hf.2 a ha
  rw [appM_eq_of_mem hf hab]
  have h1 : (opairM a b).val ∈ₘ f.val := hab
  rw [val_opairM] at h1
  exact (appM_eq_of_mem (val_isFuncM hf) h1).symm

/-- An injection of `LModel N` is an injection of `N`. -/
lemma val_isInjM {f X Y : LModel N} (h : IsInjM f X Y) : IsInjM f.val X.val Y.val := by
  refine ⟨val_isFuncM h.1, fun a₁ ha₁ a₂ ha₂ heq => ?_⟩
  have e1 := val_appM h.1 (a := liftMem X ha₁) ha₁
  have e2 := val_appM h.1 (a := liftMem X ha₂) ha₂
  have : f ⬝ₘ liftMem X ha₁ = f ⬝ₘ liftMem X ha₂ :=
    Subtype.ext (e1.trans (heq.trans e2.symm))
  exact congrArg Subtype.val (h.2 _ ha₁ _ ha₂ this)

/-- A bijection of `LModel N` is a bijection of `N`. -/
lemma val_isBijM {f X Y : LModel N} (h : IsBijM f X Y) : IsBijM f.val X.val Y.val := by
  refine ⟨val_isInjM h.1, fun b hb => ?_⟩
  obtain ⟨a, ha, hab⟩ := h.2 (liftMem Y hb) hb
  exact ⟨a.val, ha, (val_appM h.1.1 ha).symm.trans (congrArg Subtype.val hab)⟩

lemma isTransitiveM_val_iff (T : LModel N) : IsTransitiveM T ↔ IsTransitiveM T.val := by
  constructor
  · intro h x hx y hy
    exact h (liftMem T hx) hx (liftMem (liftMem T hx) hy) hy
  · intro h x hx y hy
    exact h x.val hx y.val hy

lemma isOrdinalM_val_iff (α : LModel N) : IsOrdinalM α ↔ IsOrdinalM α.val := by
  constructor
  · intro h
    refine ⟨(isTransitiveM_val_iff α).mp h.1, fun x hx => h.2.1 (liftMem α hx) hx,
      fun x hx y hy z hz h1 h2 =>
        h.2.2.1 (liftMem α hx) hx (liftMem α hy) hy (liftMem α hz) hz h1 h2,
      fun x hx y hy => ?_⟩
    rcases h.2.2.2 (liftMem α hx) hx (liftMem α hy) hy with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (congrArg Subtype.val h2))
    · exact Or.inr (Or.inr h3)
  · intro h
    refine ⟨(isTransitiveM_val_iff α).mpr h.1, fun x hx => h.2.1 x.val hx,
      fun x hx y hy z hz h1 h2 => h.2.2.1 x.val hx y.val hy z.val hz h1 h2, fun x hx y hy => ?_⟩
    rcases h.2.2.2 x.val hx y.val hy with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Subtype.ext h2))
    · exact Or.inr (Or.inr h3)

lemma isLimitOrdM_val_iff (α : LModel N) : IsLimitOrdM α ↔ IsLimitOrdM α.val := by
  unfold IsLimitOrdM
  rw [isOrdinalM_val_iff]
  constructor
  · rintro ⟨ho, ⟨a, ha⟩, hlim⟩
    refine ⟨ho, ⟨a.val, ha⟩, fun x hx => ?_⟩
    obtain ⟨b, hb, hxb⟩ := hlim (liftMem α hx) hx
    exact ⟨b.val, hb, hxb⟩
  · rintro ⟨ho, ⟨a, ha⟩, hlim⟩
    refine ⟨ho, ⟨liftMem α ha, ha⟩, fun x hx => ?_⟩
    obtain ⟨b, hb, hxb⟩ := hlim x.val hx
    exact ⟨liftMem α hb, hb, hxb⟩

/-- **A cardinal of `N` stays a cardinal in `L`** (p. 307). "The concept of cardinal, in
contrast to that of ordinal, is not absolute": the ordinals of `L` are the ordinals of `N`
(`isOrdinalM_val_iff`), but `L` has fewer bijections, so it can only gain cardinals. This is
the direction that is a theorem. The converse (a cardinal of `L` that is not one of `N`)
is possible but, as Badiou says, never demonstrable without a non-constructible set. -/
lemma isCardinalM_of_val {κ : LModel N} (h : IsCardinalM κ.val) : IsCardinalM κ := by
  refine ⟨(isOrdinalM_val_iff κ).mpr h.1, fun α hα hcard => ?_⟩
  obtain ⟨g, hg⟩ := hcard
  exact h.2 α.val hα ⟨g.val, val_isBijM hg⟩

/-- Every cardinal `κ` of `N` is a cardinal of `L` (a cardinal is an ordinal, and every
ordinal is constructible). -/
theorem isCardinalM_L_of_isCardinalM {κ : N} (hκ : IsCardinalM κ) :
    IsCardinalM (⟨κ, InL_of_ord hκ.1⟩ : LModel N) :=
  isCardinalM_of_val hκ

/-- `ω` is absolute: the `ω` of `L` is the `ω` of `N`. -/
lemma val_omegaM : (omegaM (LModel N)).val = omegaM N := by
  refine eq_omegaM_of ((isLimitOrdM_val_iff _).mp omegaM_isLimitOrd) fun u hu hulim => ?_
  exact omegaM_minimal (show liftMem (omegaM (LModel N)) hu ∈ₘ omegaM (LModel N) from hu)
    ((isLimitOrdM_val_iff _).mpr hulim)

/-- A subset of a constructible set, constructible in `N`, is a member of its power set
inside `L`. -/
lemma mem_powersetM_val {X z : LModel N} : z ∈ₘ powersetM X ↔ z.val ⊆ₘ X.val := by
  rw [mem_powersetM]
  constructor
  · intro h w hw
    exact h (liftMem z hw) hw
  · intro h w hw
    exact h w.val hw

/-- If every real of `N` is constructible, the reals of `L` are the reals of `N`. -/
lemma val_powersetM_omega (hall : ∀ x : N, x ⊆ₘ omegaM N → InL x) :
    (powersetM (omegaM (LModel N))).val = powersetM (omegaM N) := by
  refine extM fun z => ?_
  rw [mem_powersetM]
  constructor
  · intro hz
    have h1 : liftMem _ hz ∈ₘ powersetM (omegaM (LModel N)) := hz
    rw [mem_powersetM_val, val_omegaM] at h1
    exact h1
  · intro hz
    have hzL : InL z := hall z hz
    change (⟨z, hzL⟩ : LModel N) ∈ₘ powersetM (omegaM (LModel N))
    rw [mem_powersetM_val, val_omegaM]
    exact hz

/-! ### 3. Gödel's argument, relativized -/

/-- **If every real of `N` is constructible in `N`, then `N ⊨ CH`.**

`L ⊨ CH` gives, inside `L`, a bijection `g` from `𝒫(ω)^L` onto `ω₁^L`. As `L` is
transitive, `g` is still an injection of `𝒫(ω)^L` into `ω₁^L` in `N`. If every real
of `N` is constructible, `𝒫(ω)^L = 𝒫(ω)^N`. The ordinal `ω₁^L` is contained in
`ω₁^N`: each of its members is countable in `L`, hence in `N`. So `|𝒫(ω)^N| ≤ ω₁^N`,
and Cantor's theorem gives the other direction. -/
theorem CH_of_reals_constructible (hall : ∀ x : N, x ⊆ₘ omegaM N → InL x) :
    N ⊨ CH_sentence := by
  rw [models_CH_iff]
  obtain ⟨g, hg⟩ := models_CH_iff.mp (LModel_models_CH (M := N))
  have hinj : IsInjM g.val (powersetM (omegaM N)) (succCardM (omegaM (LModel N))).val := by
    have := val_isInjM hg.1
    rwa [val_powersetM_omega hall] at this
  have hsub : (succCardM (omegaM (LModel N))).val ⊆ₘ succCardM (omegaM N) := by
    intro α hα
    obtain ⟨f, hf⟩ := cardLeM_omega_of_mem_succCardM (show liftMem _ hα ∈ₘ
      succCardM (omegaM (LModel N)) from hα)
    have hf' := val_isInjM hf
    rw [val_omegaM] at hf'
    have hord : IsOrdinalM α := isOrdinalM_mem
      ((isOrdinalM_val_iff _).mp (succCardM_spec (omegaM_isCardinal (M := LModel N))).1.1) hα
    exact mem_succCardM_of_cardLeM hord ⟨f.val, hf'⟩
  exact cardLeM_antisymm (cardLeM_trans ⟨g.val, hinj⟩ (cardLeM_of_subM hsub))
    succCardM_omega_le_powersetM

/-- **If the set of reals is a constructible set, then `CH`.** A set of `L` has only
constructible members, so a constructible `𝒫(ω)` consists of constructible reals. -/
theorem CH_of_powerset_omega_constructible (h : InL (powersetM (omegaM N))) :
    N ⊨ CH_sentence :=
  CH_of_reals_constructible fun _ hx => InL_trans h (mem_powersetM.mpr hx)

end Transfer

/-! ### 4. Meditation 36's extension has a non-constructible real -/

section Cohen

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]

/-- **p. 303 fails in the Cohen extension.** For a generic filter `G` over Cohen's
poset in a countable model `M` of ZFC, the extension `S(♀) = M[G]` contains a real
(a subset of `ω`) that is not constructible in `M[G]`. -/
theorem cohen_extension_has_nonconstructible_real {G : Set M}
    (hG : IsGenericFilter (cohenPoset M) G) :
    ∃ x : ForcingExt (cohenPoset M) hG,
      x ⊆ₘ omegaM (ForcingExt (cohenPoset M) hG) ∧ ¬ InL x := by
  let _ : ForcingExt (cohenPoset M) hG ⊨ ZFC := forcingExt_models_ZFC (cohenPoset M) hG
  by_contra hcon
  push Not at hcon
  have hCH := CH_of_reals_constructible hcon
  exact (cohen_models_not_CH hG) hCH

/-- **The set of reals of `S(♀)` is not a constructible set** (it is a set of the
extension, but not of its constructible universe). -/
theorem cohen_extension_powerset_not_constructible {G : Set M}
    (hG : IsGenericFilter (cohenPoset M) G) :
    ¬ @InL _ _ (forcingExt_models_ZFC (cohenPoset M) hG)
        (powersetM (omegaM (ForcingExt (cohenPoset M) hG))) := by
  let _ : ForcingExt (cohenPoset M) hG ⊨ ZFC := forcingExt_models_ZFC (cohenPoset M) hG
  intro h
  exact (cohen_models_not_CH hG) (CH_of_powerset_omega_constructible h)

end Cohen

end Constructibility
end BeingAndEvent
