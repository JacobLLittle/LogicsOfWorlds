import LogicsOfWorlds.Object

/-!
# Scholium: the transcendental functor (LoW pp. 277–296)

Formal section: "Formal demonstration: existence of the transcendental
functor", pp. 289–295.

Badiou defines, for an object `(A, Id)`, the *transcendental functor*
`F_A(p) = {x ∈ A | Ex = p}` with "restriction" `y ↦ y ⌠ q` for `q ≤ p`. He
then proves the **complete form of the onto-logy of worlds** (p. 294): every
coherent projective representation of a territory of `p` is glued by exactly
one `ε ∈ F_A(p)`, and concludes that `F_A` is a sheaf.

This file proves that theorem in the form in which it is true, and shows by an
explicit counterexample that the literal statement ("only one element ε") is
false: the gluing element is unique only up to *prescribing the same atom*.
-/

namespace LogicsOfWorlds

namespace Appearing

variable {T : Type*} [Order.Frame T] {A : Type*} (W : Appearing T A)

/-- The **transcendental functor** on objects: the existential stratum
`F_A(p) = {x | Ex = p}` (p. 289). -/
def F (p : T) : Set A := {x | W.E x = p}

/-- `b` **realizes** the localization `a ⌠ p`, i.e. `Id(b, x) = Id(a, x) ∩ p`
for all `x`. Badiou writes `b = a ⌠ p` (p. 254); this is an equation between
atoms, not elements. -/
def Realizes (b a : A) (p : T) : Prop := W.atomOf b = W.loc a p

/-- **Lemma D** (Appendix, used p. 290): `E(a ⌠ p) = Ea ∩ p`. -/
theorem lemmaD {a b : A} {p : T} (h : W.Realizes b a p) : W.E b = W.E a ⊓ p := by
  have hb := congrFun h b
  have ha := congrFun h a
  simp only [atomOf, loc] at hb ha
  -- Id(b,a) = Ea ∩ p, and E b = Id(b,b) = Id(a,b) ∩ p
  change W.Id b b = W.Id a a ⊓ p
  rw [hb, W.symm a b, ha, inf_assoc, inf_idem]

/-- **Lemma B** (Appendix, used p. 293): localizing twice is localizing on the
conjunction, `(a ⌠ q) ⌠ q' = a ⌠ (q ∩ q')`. -/
theorem lemmaB {a b : A} {q q' : T} (h : W.Realizes b a q) :
    W.loc b q' = W.loc a (q ⊓ q') := by
  funext x
  have hx := congrFun h x
  simp only [loc] at hx ⊢
  rw [hx]
  simp only [inf_assoc]

/-- **Restriction** (p. 290): under the postulate, for `y ∈ F(p)` and
`q ≤ p`, some element of `F(q)` realizes `y ⌠ q`.

**NOTE.** The postulate gives *existence* of such an element, not a unique
one. So `y ↦ y ⌠ q` is not a function `F(p) → F(q)` on elements, and `F` is
not literally a presheaf of sets on `A`. It becomes one after passing to atoms
(`A` modulo `atomOf a = atomOf b`). -/
theorem restriction (hM : W.Materialist) {y : A} {p q : T} (hy : y ∈ W.F p)
    (hqp : q ≤ p) : ∃ y', y' ∈ W.F q ∧ W.Realizes y' y q := by
  obtain ⟨y', hy'⟩ := hM _ (W.loc_isAtom y q)
  have hR : W.Realizes y' y q := hy'.symm
  refine ⟨y', ?_, hR⟩
  change W.E y' = q
  rw [W.lemmaD hR, show W.E y = p from hy, inf_eq_right.mpr hqp]

/-- Badiou's coherence condition `x_q ‡ x_q'` is exactly the sheaf-theoretic
matching condition `x_q ⌠ (q ∩ q') = x_q' ⌠ (q ∩ q')` (p. 293). -/
theorem compat_iff_matching {x x' : A} {q q' : T} (hx : W.E x = q) (hx' : W.E x' = q') :
    W.Compat x x' ↔ W.loc x q' = W.loc x' q := by
  simp only [Compat, hx, hx']

/-- **Complete form of the onto-logy of worlds** (p. 294), in the form in
which it is true.

Let `Θ` be a territory of `p` (`p = ΣΘ`) and `x : T → A` a coherent
projective representation (`E(x q) = q` and `x q ‡ x q'` on `Θ`). Under the
postulate of materialism there is `ε` with

1. `Eε = p`, i.e. `ε ∈ F_A(p)`;
2. `ε ⌠ q = x_q` for every `q ∈ Θ` (as atoms);
3. `ε` is the envelope of the `x_q` for `<`;
4. any other `ε'` with properties 1–2 prescribes the same atom as `ε`. -/
theorem complete_form (hM : W.Materialist) (Θ : Set T) (x : T → A)
    (hx : ∀ q ∈ Θ, W.E (x q) = q)
    (coh : ∀ q ∈ Θ, ∀ q' ∈ Θ, W.Compat (x q) (x q')) :
    ∃ ε, W.E ε = sSup Θ ∧
      (∀ q ∈ Θ, W.loc ε q = W.atomOf (x q)) ∧
      (∀ q ∈ Θ, W.Le (x q) ε) ∧
      (∀ c, (∀ q ∈ Θ, W.Le (x q) c) → W.Le ε c) ∧
      (∀ ε', W.E ε' = sSup Θ → (∀ q ∈ Θ, W.loc ε' q = W.atomOf (x q)) →
        W.atomOf ε' = W.atomOf ε) := by
  have hB : W.PairwiseCompat (x '' Θ) := by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
    exact coh q hq q' hq'
  obtain ⟨ε, hup, hlub, hE⟩ := W.P7 hM hB
  have hup' : ∀ q ∈ Θ, W.Le (x q) ε := fun q hq => hup _ ⟨q, hq, rfl⟩
  -- Step 1 (p. 294): Eε = Σ{E x_q} = ΣΘ.
  have hEε : W.E ε = sSup Θ := by
    rw [hE, iSup_image, sSup_eq_iSup]
    exact iSup_congr fun q => iSup_congr fun hq => hx q hq
  -- Step 2 (p. 294): x_q < ε gives x_q = ε ⌠ E x_q = ε ⌠ q.
  have hloc : ∀ q ∈ Θ, W.loc ε q = W.atomOf (x q) := fun q hq => by
    have := (W.Le_iff_loc (x q) ε).mp (hup' q hq)
    rw [this, hx q hq]
  refine ⟨ε, hEε, hloc, hup', fun c hc => hlub c ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hc q hq
  · -- Uniqueness up to atoms (Badiou claims more; see `not_unique` below).
    intro ε' hE' hloc'
    have key : ∀ e, W.E e = sSup Θ → (∀ q ∈ Θ, W.loc e q = W.atomOf (x q)) →
        ∀ y, W.Id e y = ⨆ q ∈ Θ, W.Id (x q) y := by
      intro e he hl y
      calc W.Id e y = W.Id e y ⊓ W.E e := (inf_eq_left.mpr (W.Id_le_E_left e y)).symm
        _ = ⨆ q ∈ Θ, W.Id e y ⊓ q := by rw [he, inf_sSup_eq]
        _ = ⨆ q ∈ Θ, W.Id (x q) y :=
          iSup_congr fun q => iSup_congr fun hq => congrFun (hl q hq) y
    funext y
    exact (key ε' hE' hloc' y).trans (key ε hEε hloc y).symm

end Appearing

/-! ## Counterexample: the gluing element is not unique

Badiou states that "there always exists only one element ε of F_A(p)"
(p. 294). Take the two-valued transcendental `Prop` and `A = {0, 1, 2}` with
`Id(x, y)` true iff neither `x` nor `y` is `2`. So `0` and `1` exist
maximally and are absolutely identical in appearing, while `2` inexists.
This object satisfies the postulate of materialism. With the territory
`Θ = {⊤}` of `p = ⊤` and `x_⊤ = 0`, both `ε = 0` and `ε = 1` satisfy every
condition of the theorem, and `0 ≠ 1`. -/

namespace Counterexample

/-- The object. -/
def W : Appearing Prop (Fin 3) where
  Id x y := x ≠ 2 ∧ y ≠ 2
  symm _ _ := propext and_comm
  trans _ _ _ h := ⟨h.1.1, h.2.2⟩

theorem materialist : W.Materialist := by
  intro α hα
  have h2 : ¬ α 2 := fun h => (hα.ax2 2 2 ⟨h, h⟩).1 rfl
  have h01 : α 0 ↔ α 1 :=
    ⟨fun h => hα.ax1 0 1 ⟨h, by decide, by decide⟩,
     fun h => hα.ax1 1 0 ⟨h, by decide, by decide⟩⟩
  by_cases h0 : α 0
  · refine ⟨0, funext fun y => propext ?_⟩
    obtain ⟨_ | _ | _ | n, hn⟩ := y
    · simpa [Appearing.atomOf, W] using h0
    · simpa [Appearing.atomOf, W] using h01.mp h0
    · simpa [Appearing.atomOf, W] using h2
    · omega
  · refine ⟨2, funext fun y => propext ?_⟩
    obtain ⟨_ | _ | _ | n, hn⟩ := y
    · simpa [Appearing.atomOf, W] using h0
    · simpa [Appearing.atomOf, W] using (not_congr h01).mp h0
    · simpa [Appearing.atomOf, W] using h2
    · omega

/-- Both `0` and `1` glue the representation `x_⊤ = 0` of the territory
`{⊤}`: same existence, same localization on every `q ∈ Θ`. -/
theorem not_unique :
    ∃ ε ε' : Fin 3, ε ≠ ε' ∧
      W.E ε = sSup ({⊤} : Set Prop) ∧ W.E ε' = sSup ({⊤} : Set Prop) ∧
      (∀ q ∈ ({⊤} : Set Prop), W.loc ε q = W.atomOf 0) ∧
      (∀ q ∈ ({⊤} : Set Prop), W.loc ε' q = W.atomOf 0) := by
  refine ⟨0, 1, by decide, ?_, ?_, ?_, ?_⟩
  · simp [Appearing.E, W]
  · simp [Appearing.E, W]
  · rintro q rfl
    funext y
    simp [Appearing.loc, Appearing.atomOf, W]
  · rintro q rfl
    funext y
    simp [Appearing.loc, Appearing.atomOf, W]

end Counterexample

end LogicsOfWorlds
