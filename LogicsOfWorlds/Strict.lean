import LogicsOfWorlds.Topos

/-!
# The alternative reading: a *unique* prescribing element

Badiou's definition of a real atom (p. 250) literally asks for "a single
a ∈ A". We formalized "real" as existence (Finding 4) because p. 251 says
the opposite: "two ontologically different elements a and b" can prescribe
the same atom.

This file takes the literal reading seriously. Under the **strict
postulate** (every atom is prescribed by exactly one element):

* elements that appear identical are identical (`strict_injective`);
* the gluing element of the complete form of the onto-logy of worlds is
  unique (`strict_complete_form_unique`), so Finding 1 disappears;
* the proper inexistent is unique (`strict_inexistent_unique`), so
  Finding 9 disappears;
* the one-point inexistent object is initial among strict objects
  (`strict_initial`), so the obstruction of Finding 11 disappears.

So there is a consistent reading under which Badiou's later uniqueness
claims hold. Its price is exactly the denial of p. 251: no two distinct
elements may ever appear identical in any world.
-/

namespace LogicsOfWorlds

variable {T : Type*} [Order.Frame T]

namespace Appearing

variable {A : Type*} (W : Appearing T A)

/-- The literal postulate: every atom has exactly one prescribing element. -/
def StrictMaterialist : Prop := ∀ α, W.IsAtom α → ∃! a, α = W.atomOf a

theorem StrictMaterialist.materialist (h : W.StrictMaterialist) : W.Materialist :=
  fun α hα => (h α hα).exists

/-- Under the strict postulate, prescribing the same atom means being equal. -/
theorem strict_injective (h : W.StrictMaterialist) {a b : A}
    (hab : W.atomOf a = W.atomOf b) : a = b := by
  obtain ⟨c, -, hc⟩ := h _ (W.atomOf_isAtom a)
  exact (hc a rfl).trans (hc b hab).symm

/-- Under the strict postulate, P.2 becomes: `a = b ↔ Ea = Eb = Id(a, b)`.
In particular, two elements that "appear absolutely identical" are equal,
contradicting the remark on p. 251. -/
theorem strict_eq_iff (h : W.StrictMaterialist) (a b : A) :
    a = b ↔ (W.E a = W.Id a b ∧ W.E b = W.Id a b) := by
  rw [← P2]
  exact ⟨fun h => h ▸ rfl, W.strict_injective h⟩

/-- Finding 1 disappears: the gluing element is unique. -/
theorem strict_complete_form_unique (h : W.StrictMaterialist) (Θ : Set T) (x : T → A)
    (hx : ∀ q ∈ Θ, W.E (x q) = q)
    (coh : ∀ q ∈ Θ, ∀ q' ∈ Θ, W.Compat (x q) (x q')) :
    ∃! ε, W.E ε = sSup Θ ∧ ∀ q ∈ Θ, W.loc ε q = W.atomOf (x q) := by
  obtain ⟨ε, hE, hloc, -, -, huniq⟩ := W.complete_form h.materialist Θ x hx coh
  exact ⟨ε, ⟨hE, hloc⟩, fun ε' ⟨hE', hloc'⟩ =>
    W.strict_injective h (huniq ε' hE' hloc')⟩

/-- Finding 9 disappears: the inexistent is unique. -/
theorem strict_inexistent_unique (h : W.StrictMaterialist) :
    ∃! z, W.E z = ⊥ := by
  obtain ⟨z, hz⟩ := W.exists_inexistent h.materialist
  exact ⟨z, hz, fun z' hz' =>
    W.strict_injective h ((W.inexistent_atom hz').trans (W.inexistent_atom hz).symm)⟩

end Appearing

/-- The one-point object whose only element inexists. -/
def point : Appearing T PUnit where
  Id _ _ := ⊥
  symm _ _ := rfl
  trans _ _ _ := inf_le_left

theorem point_strict : (point (T := T)).StrictMaterialist := by
  intro α hα
  refine ⟨PUnit.unit, funext fun x => ?_, fun _ _ => rfl⟩
  have := hα.ax2 x x
  simp only [inf_idem] at this
  exact le_bot_iff.mp this

/-- Finding 11's obstruction disappears: among strict objects the point is
initial, i.e. there is exactly one relation from it to any strict object. -/
theorem strict_initial {B : Type*} (WB : Appearing T B) (hB : WB.StrictMaterialist) :
    ∃ ρ : Relation (point (T := T)) WB,
      ∀ ρ' : Relation (point (T := T)) WB, ρ'.toFun = ρ.toFun := by
  obtain ⟨z, hz, hzu⟩ := WB.strict_inexistent_unique hB
  have hnull := WB.inexistent_atom hz
  refine ⟨⟨fun _ => z, fun _ => hz, fun _ _ p _ => ?_⟩, fun ρ' => funext fun u => ?_⟩
  · funext y
    simp only [Appearing.loc, hnull, bot_inf_eq]
  · apply hzu
    rw [ρ'.map_E]
    rfl

end LogicsOfWorlds
