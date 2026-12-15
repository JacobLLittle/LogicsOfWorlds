import LogicsOfWorlds.Functor

/-!
# Book VII, Section 3: Formal theory of the body (LoW pp. 483–491)

Setting (p. 483–484): a site-object `(A, Id)` after the event, whose former
proper inexistent `ε` now exists maximally, `Eε = M`.

* `x` **incorporates itself into the evental present** iff `Id(x, ε) = Ex`,
  equivalently `x < ε` (p. 484–485).
* The **body** is `C_ε = {x | x < ε}` (p. 485).
* For a **point** `φ` (Book VI; here only its properties used in Book VII:
  `φ` is monotone and `φ(M) = 1`), `x` **affirms** `φ` iff `φ(Ex) = 1`, the
  **efficacious part** is `C_φ = {x ∈ C_ε | x ≠ ε, φ(Ex) = 1}`, and an
  **organ** is the envelope of `C_φ` when it is distinct from `ε` (p. 488).

Results: Badiou's formulas 1–7 (p. 487) and his claims about organs are
proved. Formula 8 is false, and the distinction "organ / inorganic" is not
well defined, both for the reason met throughout this project: envelopes
and "antisymmetry" hold only up to prescribing the same atom. A repaired
definition of organ is given and shown to be well defined.
-/

namespace LogicsOfWorlds

namespace Appearing

variable {T : Type*} [Order.Frame T] {A : Type*} (W : Appearing T A)

/-- Incorporation into the evental present (p. 484). -/
def Incorporated (ε x : A) : Prop := W.Id x ε = W.E x

/-- Formula 3 (p. 487): incorporation is `x < ε`. -/
theorem incorporated_iff_le (ε x : A) : W.Incorporated ε x ↔ W.Le x ε := eq_comm

/-- The body `C_ε` (p. 485). -/
def body (ε : A) : Set A := {x | W.Le x ε}

/-- Elements of a body are pairwise compatible (p. 485, via P.5). -/
theorem body_compat {ε x y : A} (hx : x ∈ W.body ε) (hy : y ∈ W.body ε) :
    W.Compat x y := W.P5 hx hy

/-- Formula 6: `ε ∈ C_ε`. -/
theorem self_mem_body (ε : A) : ε ∈ W.body ε := W.Le_refl ε

/-- `e` is an envelope (least upper bound for `<`) of `B`. -/
def IsEnvelope (B : Set A) (e : A) : Prop :=
  (∀ b ∈ B, W.Le b e) ∧ ∀ c, (∀ b ∈ B, W.Le b c) → W.Le e c

/-- Formula 7: `ε` is the envelope of its body. -/
theorem self_isEnvelope_body (ε : A) : W.IsEnvelope (W.body ε) ε :=
  ⟨fun _ hb => hb, fun _ hc => hc ε (W.self_mem_body ε)⟩

/-- Formula 8, in the form in which it is true: a body element of maximal
existence prescribes the same atom as `ε`. -/
theorem body_max_atom {ε x : A} (hε : W.E ε = ⊤) (hx : x ∈ W.body ε) (hxM : W.E x = ⊤) :
    W.atomOf x = W.atomOf ε := by
  apply W.Le_antisymm hx
  change W.E ε = W.Id ε x
  rw [hε, W.symm, ← hx, hxM]

/-- The properties of a point that Book VII uses (p. 488–489). -/
structure PointLike (T : Type*) [Order.Frame T] where
  φ : T → Prop
  mono : Monotone φ
  top : φ ⊤

/-- The efficacious part `C_φ` (p. 488). -/
def efficacious (ε : A) (P : PointLike T) : Set A :=
  {x | x ∈ W.body ε ∧ x ≠ ε ∧ P.φ (W.E x)}

/-- `ε` affirms every point (p. 488). -/
theorem self_affirms {ε : A} (hε : W.E ε = ⊤) (P : PointLike T) : P.φ (W.E ε) :=
  hε ▸ P.top

/-- An envelope of the efficacious part lies in the body (p. 489). -/
theorem envelope_mem_body {ε e : A} (P : PointLike T)
    (he : W.IsEnvelope (W.efficacious ε P) e) : e ∈ W.body ε :=
  he.2 ε fun _ hb => hb.1

/-- An envelope of a nonempty efficacious part affirms the point (p. 489). -/
theorem envelope_affirms {ε e : A} (P : PointLike T)
    (he : W.IsEnvelope (W.efficacious ε P) e) (hne : (W.efficacious ε P).Nonempty) :
    P.φ (W.E e) := by
  obtain ⟨x, hx⟩ := hne
  have hle : W.E x ≤ W.E e := (he.1 x hx).le.trans (W.Id_le_E_right x e)
  exact P.mono hle hx.2.2

/-- **The organ is immanent to its efficacious part** (p. 489): an envelope
distinct from `ε` of a nonempty efficacious part belongs to it. -/
theorem organ_mem_efficacious {ε e : A} (P : PointLike T)
    (he : W.IsEnvelope (W.efficacious ε P) e) (hne : (W.efficacious ε P).Nonempty)
    (hneq : e ≠ ε) : e ∈ W.efficacious ε P :=
  ⟨W.envelope_mem_body P he, hneq, W.envelope_affirms P he hne⟩

/-- Envelopes are unique up to prescribing the same atom. -/
theorem envelope_atom_unique {B : Set A} {e e' : A} (he : W.IsEnvelope B e)
    (he' : W.IsEnvelope B e') : W.atomOf e = W.atomOf e' :=
  W.Le_antisymm (he.2 e' he'.1) (he'.2 e he.1)

/-- **Repaired notion of organ.** The body treats the point iff some (hence
every) envelope of the efficacious part prescribes an atom different from
`ε`'s. -/
def TreatsPoint (ε : A) (P : PointLike T) : Prop :=
  ∃ e, W.IsEnvelope (W.efficacious ε P) e ∧ W.atomOf e ≠ W.atomOf ε

theorem treatsPoint_iff_forall {ε e : A} {P : PointLike T}
    (he : W.IsEnvelope (W.efficacious ε P) e) :
    W.TreatsPoint ε P ↔ W.atomOf e ≠ W.atomOf ε := by
  constructor
  · rintro ⟨e', he', hne⟩
    rwa [W.envelope_atom_unique he he']
  · exact fun h => ⟨e, he, h⟩

end Appearing

/-! ## Counterexamples

Reuse the object of `Counterexample.W`: `A = {0, 1, 2}` over `Prop`, where
`0` and `1` exist maximally and are absolutely identical, and `2` inexists.
Take `ε = 0` (existing maximally, as after the event) and the point
`φ = id`. -/

namespace BodyCounterexample

open Counterexample

/-- The identity point of the two-valued transcendental. -/
def idPoint : Appearing.PointLike Prop := ⟨id, fun _ _ h => h, trivial⟩

/-- **Formula 8 is false** (p. 487): `1` is in the body, differs from `ε = 0`,
and exists maximally. Badiou's proof concludes `x = ε` "by dint of
anti-symmetry" (p. 486), but `<` is antisymmetric only up to atoms. -/
theorem formula8_false :
    W.E 0 = ⊤ ∧ (1 : Fin 3) ∈ W.body 0 ∧ (1 : Fin 3) ≠ 0 ∧ W.E 1 = ⊤ := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · simp [Appearing.E, W]
  · change W.E 1 = W.Id 1 0
    simp [Appearing.E, W]
  · simp [Appearing.E, W]

theorem one_mem_eff : (1 : Fin 3) ∈ W.efficacious 0 idPoint :=
  ⟨formula8_false.2.1, by decide, by simp [idPoint, Appearing.E, W]⟩

theorem le_iff_exists (b c : Fin 3) : W.Le b c ↔ ((b ≠ 2 → c ≠ 2)) := by
  change ((b ≠ 2 ∧ b ≠ 2) = (b ≠ 2 ∧ c ≠ 2)) ↔ _
  constructor
  · intro h hb
    have := (h ▸ ⟨hb, hb⟩ : b ≠ 2 ∧ c ≠ 2)
    exact this.2
  · intro h
    apply propext
    constructor
    · exact fun ⟨hb, _⟩ => ⟨hb, h hb⟩
    · exact fun ⟨hb, _⟩ => ⟨hb, hb⟩

/-- Both `0 = ε` and `1 ≠ ε` are envelopes of the efficacious part, so
Badiou's "organ: the envelope, to the extent that it is distinct from ε"
(p. 488) gives opposite verdicts depending on which envelope is chosen. -/
theorem organ_ill_defined :
    W.IsEnvelope (W.efficacious 0 idPoint) 0 ∧ W.IsEnvelope (W.efficacious 0 idPoint) 1 ∧
      (1 : Fin 3) ≠ 0 := by
  have hupper : ∀ e : Fin 3, e ≠ 2 → ∀ b ∈ W.efficacious 0 idPoint, W.Le b e :=
    fun e he b _ => (le_iff_exists b e).mpr fun _ => he
  have hleast : ∀ e : Fin 3, ∀ c, (∀ b ∈ W.efficacious 0 idPoint, W.Le b c) → W.Le e c :=
    fun e c hc => (le_iff_exists e c).mpr fun _ =>
      (le_iff_exists 1 c).mp (hc 1 one_mem_eff) (by decide)
  exact ⟨⟨hupper 0 (by decide), hleast 0⟩, ⟨hupper 1 (by decide), hleast 1⟩, by decide⟩

end BodyCounterexample

end LogicsOfWorlds
