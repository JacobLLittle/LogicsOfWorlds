import LogicsOfWorlds.Transcendental

/-!
# Book III, Section 3: Atomic Logic (LoW pp. 243–266)

Each definition cites the page where Badiou states it. Proposition names
(`P1`, `P2`, …) follow his numbering. Notes marked **NOTE** record places
where the formal statement needed a decision, or where the Lean proof differs
from Badiou's.
-/

namespace LogicsOfWorlds

variable {T : Type*} [Order.Frame T]

/-- **Function of appearing** (§1, p. 243–244). A set `A` indexed on a
transcendental `T` by `Id : A → A → T`, satisfying

* Ax. Id.1 (symmetry): `Id(x, y) = Id(y, x)`
* Ax. Id.2 (transitivity): `Id(x, y) ∩ Id(y, z) ≤ Id(x, z)`

Reflexivity is deliberately omitted (p. 244). In standard terms this is a
`T`-valued set (an Ω-set in Goldblatt / Fourman–Scott). -/
structure Appearing (T : Type*) [Order.Frame T] (A : Type*) where
  Id : A → A → T
  symm : ∀ x y, Id x y = Id y x
  trans : ∀ x y z, Id x y ⊓ Id y z ≤ Id x z

namespace Appearing

variable {A : Type*} (W : Appearing T A)

/-- **Degree of existence** `Ex := Id(x, x)` (§3, p. 246). -/
def E (x : A) : T := W.Id x x

/-- **P.1** (p. 246–247): `Id(x, y) ≤ Ex ∩ Ey`. -/
theorem P1 (x y : A) : W.Id x y ≤ W.E x ⊓ W.E y := by
  refine le_inf ?_ ?_
  · have h := W.trans x y x
    rw [W.symm y x, inf_idem] at h
    exact h
  · have h := W.trans y x y
    rw [W.symm y x, inf_idem] at h
    exact h

theorem Id_le_E_left (x y : A) : W.Id x y ≤ W.E x := (W.P1 x y).trans inf_le_left
theorem Id_le_E_right (x y : A) : W.Id x y ≤ W.E y := (W.P1 x y).trans inf_le_right

/-- **Atom of appearing** (§4, p. 248–249): a phenomenal component
`α : A → T` satisfying

* Ax. α.1: `α(x) ∩ Id(x, y) ≤ α(y)`
* Ax. α.2: `α(x) ∩ α(y) ≤ Id(x, y)` -/
structure IsAtom (α : A → T) : Prop where
  ax1 : ∀ x y, α x ⊓ W.Id x y ≤ α y
  ax2 : ∀ x y, α x ⊓ α y ≤ W.Id x y

/-- The atom prescribed by an element: `a(x) := Id(a, x)` (§5, p. 250). -/
def atomOf (a : A) : A → T := fun x => W.Id a x

/-- Every element prescribes an atom (§5, p. 250). -/
theorem atomOf_isAtom (a : A) : W.IsAtom (W.atomOf a) where
  ax1 x y := W.trans a x y
  ax2 x y := by
    simp only [atomOf]
    rw [W.symm a x]
    exact W.trans x a y

/-- **Real atom** (§5, p. 250): an atom of the form `Id(a, -)`.

**NOTE.** Badiou's wording asks for a *single* `a`. Read literally this
contradicts his own remark on p. 251 (and P.2) that distinct elements can
prescribe the same atom. We formalize "real" as existence of some `a`. -/
def IsReal (α : A → T) : Prop := ∃ a, α = W.atomOf a

/-- **Postulate of materialism** (§5–6, p. 250–251): every atom is real.
An *object* is a pair `(A, Id)` satisfying this postulate. -/
def Materialist : Prop := ∀ α, W.IsAtom α → W.IsReal α

/-- **P.2** (p. 252): `a` and `b` prescribe the same atom iff
`Ea = Eb = Id(a, b)`. -/
theorem P2 (a b : A) :
    W.atomOf a = W.atomOf b ↔ (W.E a = W.Id a b ∧ W.E b = W.Id a b) := by
  constructor
  · intro h
    have ha := congrFun h a
    have hb := congrFun h b
    simp only [atomOf] at ha hb
    refine ⟨?_, ?_⟩
    · rw [E, ha, W.symm]
    · rw [E, ← hb]
  · rintro ⟨ha, hb⟩
    funext x
    simp only [atomOf]
    apply le_antisymm
    · -- Id(a,x) = Id(a,x) ∩ Ea ≤ Id(b,a) ∩ Id(a,x) ≤ Id(b,x)
      calc W.Id a x = W.Id b a ⊓ W.Id a x := by
              rw [W.symm b a, ← ha, inf_eq_right.mpr (W.Id_le_E_left a x)]
        _ ≤ W.Id b x := W.trans b a x
    · calc W.Id b x = W.Id a b ⊓ W.Id b x := by
              rw [← hb, inf_eq_right.mpr (W.Id_le_E_left b x)]
        _ ≤ W.Id a x := W.trans a b x

/-! ## Atomic logic 1: localization (§7, p. 252–255) -/

/-- **Localization** of an atom on a degree: `(a ⌠ p)(x) := a(x) ∩ p`
(p. 253). -/
def loc (a : A) (p : T) : A → T := fun x => W.atomOf a x ⊓ p

/-- The localization of an atom is an atom (p. 253–254). -/
theorem loc_isAtom (a : A) (p : T) : W.IsAtom (W.loc a p) where
  ax1 x y := by
    simp only [loc]
    calc W.atomOf a x ⊓ p ⊓ W.Id x y = (W.atomOf a x ⊓ W.Id x y) ⊓ p := by ac_rfl
      _ ≤ W.atomOf a y ⊓ p := inf_le_inf_right p ((W.atomOf_isAtom a).ax1 x y)
  ax2 x y := by
    simp only [loc]
    exact (inf_le_inf inf_le_left inf_le_left).trans ((W.atomOf_isAtom a).ax2 x y)

/-- Under the postulate, every localization is prescribed by an element
`b = a ⌠ p` with `Id(b, x) = Id(a, x) ∩ p` (p. 254). -/
theorem exists_loc_element (hM : W.Materialist) (a : A) (p : T) :
    ∃ b, ∀ x, W.Id b x = W.Id a x ⊓ p := by
  obtain ⟨b, hb⟩ := hM _ (W.loc_isAtom a p)
  exact ⟨b, fun x => (congrFun hb x).symm⟩

/-! ## Atomic logic 2: compatibility (§8, p. 255–257) -/

/-- **Compatibility** `a ‡ b ↔ a ⌠ Eb = b ⌠ Ea` (p. 255). -/
def Compat (a b : A) : Prop := W.loc a (W.E b) = W.loc b (W.E a)

/-- **P.3** (p. 256, converse in Appendix 1, p. 271–273):
`a ‡ b ↔ Ea ∩ Eb ≤ Id(a, b)` (equivalently `= Id(a, b)`, by P.1). -/
theorem P3 (a b : A) : W.Compat a b ↔ W.E a ⊓ W.E b ≤ W.Id a b := by
  constructor
  · intro h
    have hb := congrFun h b
    simp only [loc, atomOf] at hb
    -- Id(a,b) ∩ Eb = Eb ∩ Ea
    rw [← E] at hb
    rw [inf_comm (W.E a), ← hb]
    exact inf_le_left
  · intro h
    funext x
    simp only [loc, atomOf]
    have key : ∀ a b : A, W.E a ⊓ W.E b ≤ W.Id a b →
        W.Id a x ⊓ W.E b ≤ W.Id b x ⊓ W.E a := by
      intro a b h
      have hx : W.Id a x ≤ W.E a := W.Id_le_E_left a x
      refine le_inf ?_ (inf_le_left.trans hx)
      calc W.Id a x ⊓ W.E b ≤ W.Id b a ⊓ W.Id a x := by
            refine le_inf ?_ inf_le_left
            rw [W.symm b a]
            exact (inf_le_inf_right _ hx).trans h
        _ ≤ W.Id b x := W.trans b a x
    apply le_antisymm (key a b h)
    apply key b a
    rw [inf_comm, W.symm]
    exact h

/-! ## Atomic logic 3: order (§9, p. 257–259) -/

/-- **Onto-logical order** `a < b ↔ Ea = Id(a, b)` (p. 257). Badiou writes
`<` but it is reflexive; we write `Le`. -/
def Le (a b : A) : Prop := W.E a = W.Id a b

/-- **P.4**, part 1 (p. 257–258): `a < b ↔ (a ‡ b ∧ Ea ≤ Eb)`. -/
theorem P4 (a b : A) : W.Le a b ↔ (W.Compat a b ∧ W.E a ≤ W.E b) := by
  rw [P3]
  constructor
  · intro h
    have hab : W.E a ≤ W.E b := h.le.trans (W.Id_le_E_right a b)
    exact ⟨h ▸ inf_le_left, hab⟩
  · rintro ⟨hc, hab⟩
    apply le_antisymm
    · rwa [inf_eq_left.mpr hab] at hc
    · exact W.Id_le_E_left a b

theorem Le_refl (a : A) : W.Le a a := rfl

/-- **P.4**, transitivity (p. 258). -/
theorem Le_trans {a b c : A} (hab : W.Le a b) (hbc : W.Le b c) : W.Le a c := by
  apply le_antisymm _ (W.Id_le_E_left a c)
  have h1 : W.E a ≤ W.E b := hab.le.trans (W.Id_le_E_right a b)
  calc W.E a = W.E a ⊓ W.E b := (inf_eq_left.mpr h1).symm
    _ = W.Id a b ⊓ W.Id b c := by rw [← hab, ← hbc]
    _ ≤ W.Id a c := W.trans a b c

/-- **P.4**, antisymmetry (p. 258–259). Antisymmetry holds only *up to the
atom prescribed*, not up to ontological equality, as Badiou himself warns
("ontological amphiboly"). So `Le` is a preorder on `A`, and a partial order
on atoms. -/
theorem Le_antisymm {a b : A} (hab : W.Le a b) (hba : W.Le b a) :
    W.atomOf a = W.atomOf b := by
  rw [P2]
  exact ⟨hab, by rw [hba, W.symm]⟩

/-- **P.5** (p. 260): two elements with a common upper bound are compatible. -/
theorem P5 {a b c : A} (hac : W.Le a c) (hbc : W.Le b c) : W.Compat a b := by
  rw [P3]
  calc W.E a ⊓ W.E b = W.Id a c ⊓ W.Id c b := by rw [← hac, hbc, W.symm]
    _ ≤ W.Id a b := W.trans a c b

/-- The topological characterization of order (p. 260–261, Appendix 2):
`a < b ↔ a = b ⌠ Ea`, read as equality of atoms. -/
theorem Le_iff_loc (a b : A) :
    W.Le a b ↔ W.atomOf a = W.loc b (W.E a) := by
  constructor
  · intro h
    funext x
    simp only [loc, atomOf]
    apply le_antisymm
    · refine le_inf ?_ (W.Id_le_E_left a x)
      calc W.Id a x = W.Id b a ⊓ W.Id a x := by
            rw [W.symm b a, ← h, inf_eq_right.mpr (W.Id_le_E_left a x)]
        _ ≤ W.Id b x := W.trans b a x
    · rw [h]
      calc W.Id b x ⊓ W.Id a b = W.Id a b ⊓ W.Id b x := inf_comm _ _
        _ ≤ W.Id a x := W.trans a b x
  · intro h
    have ha := congrFun h a
    simp only [loc, atomOf] at ha
    apply le_antisymm _ (W.Id_le_E_left a b)
    have : W.E a ≤ W.Id b a := by
      calc W.E a = W.Id b a ⊓ W.E a := ha
        _ ≤ W.Id b a := inf_le_left
    rwa [W.symm b a] at this

/-! ## Atomic logic 5: real synthesis (§11, p. 261–266) -/

/-- **P.6** (p. 262, proof in Appendix 3, p. 275–276): if `b ‡ b'` then
`b(x) ∩ b'(y) ≤ Id(x, y)`.

**NOTE.** Badiou says this property is "constructed on the basis of the
postulate of materialism". The proof below does not use the postulate. -/
theorem P6 {b b' : A} (h : W.Compat b b') (x y : A) :
    W.atomOf b x ⊓ W.atomOf b' y ≤ W.Id x y := by
  rw [P3] at h
  simp only [atomOf]
  have hb : W.Id b x ≤ W.E b := W.Id_le_E_left b x
  have hb' : W.Id b' y ≤ W.E b' := W.Id_le_E_left b' y
  calc W.Id b x ⊓ W.Id b' y
      ≤ W.Id x b ⊓ W.Id b b' ⊓ W.Id b' y := by
        refine le_inf (le_inf ?_ ?_) inf_le_right
        · rw [W.symm]; exact inf_le_left
        · exact (inf_le_inf hb hb').trans h
    _ ≤ W.Id x b' ⊓ W.Id b' y := inf_le_inf_right _ (W.trans x b b')
    _ ≤ W.Id x y := W.trans x b' y

/-- Pairwise compatibility of a region `B ⊆ A`. -/
def PairwiseCompat (B : Set A) : Prop := ∀ b ∈ B, ∀ b' ∈ B, W.Compat b b'

/-- The candidate envelope `π(x) := Σ { Id(b, x) | b ∈ B }` (p. 263). -/
def envelopeFn (B : Set A) : A → T := fun x => ⨆ b ∈ B, W.Id b x

/-- **Lemma Ψ** (p. 263–265): if `B` is pairwise compatible then `π` is an
atom.

**NOTE.** In the text the step `Id(b, x) ∩ Id(b', y) ≤ Id(x, y)` is credited
to P.5, but it is P.6. -/
theorem lemmaPsi {B : Set A} (hB : W.PairwiseCompat B) :
    W.IsAtom (W.envelopeFn B) where
  ax1 x y := by
    simp only [envelopeFn]
    rw [iSup₂_inf_eq]
    exact iSup₂_mono fun b _ => W.trans b x y
  ax2 x y := by
    simp only [envelopeFn]
    rw [iSup₂_inf_eq]
    refine iSup₂_le fun b hb => ?_
    rw [inf_iSup₂_eq]
    exact iSup₂_le fun b' hb' => W.P6 (hB b hb b' hb') x y

/-- **P.7, the fundamental theorem of atomic logic** (p. 263, proof
p. 265–266): under the postulate of materialism, every pairwise compatible
region `B` has an envelope `ε` for the order `<`, with `Eε = Σ {Eb | b ∈ B}`
(lemma e(Ψ)). -/
theorem P7 (hM : W.Materialist) {B : Set A} (hB : W.PairwiseCompat B) :
    ∃ ε, (∀ b ∈ B, W.Le b ε) ∧ (∀ c, (∀ b ∈ B, W.Le b c) → W.Le ε c) ∧
      W.E ε = ⨆ b ∈ B, W.E b := by
  -- Lemma Ψ plus the postulate give a real element `ε` prescribing `π`.
  obtain ⟨ε, hε⟩ := hM _ (W.lemmaPsi hB)
  have hεx : ∀ x, W.Id ε x = ⨆ b ∈ B, W.Id b x := fun x => (congrFun hε x).symm
  -- `ε` is an upper bound (p. 265).
  have hup : ∀ b ∈ B, W.Le b ε := fun b hb => by
    apply le_antisymm _ (W.Id_le_E_left b ε)
    rw [W.symm b ε, hεx]
    exact le_iSup₂_of_le b hb le_rfl
  -- Lemma e(Ψ): `Eε = Σ Eb` (p. 265).
  have heΨ : W.E ε = ⨆ b ∈ B, W.E b := by
    calc W.E ε = ⨆ b ∈ B, W.Id b ε := hεx ε
      _ = ⨆ b ∈ B, W.E b := iSup_congr fun b => iSup_congr fun hb => (hup b hb).symm
  -- `ε` is least (p. 265–266).
  refine ⟨ε, hup, fun c hc => ?_, heΨ⟩
  change W.E ε = W.Id ε c
  rw [heΨ, hεx]
  exact iSup_congr fun b => iSup_congr fun hb => hc b hb

end Appearing

end LogicsOfWorlds
