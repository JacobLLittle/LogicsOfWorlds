import LogicsOfWorlds.Sheaf
import LogicsOfWorlds.Strict

/-!
# The repaired topos claim

`Topos.lean` shows that Badiou's category of objects and relations is not a
topos as defined. Here we show what *is* true once relations are identified
when they agree up to atoms:

* a relation `ρ : A → B` induces a morphism of the sheaves of atoms
  (`Relation.toAtomMap`), preserving extent and localization;
* conversely every such morphism comes from a relation (`ofAtomMap`), so the
  correspondence is **full**;
* the two constructions are inverse up to atoms, so it is **faithful** on the
  quotient;
* it respects composition;
* in the quotient category, the one-point inexistent object is **initial**.

Together with `Sheaf.lean` (atoms form a sheaf on `T`), this says: Badiou's
category, taken up to "prescribes the same atom", embeds fully and
faithfully into sheaves on `T`. What remains for the full statement
"equivalent to `Sh(T)`" is essential surjectivity (every sheaf on `T` comes
from some object), which is the Fourman–Scott completion theorem; see
`ROADMAP.md`.
-/

namespace LogicsOfWorlds

variable {T : Type*} [Order.Frame T]

/-- A morphism of sheaves of atoms: a map on components that sends atoms to
atoms and preserves extent and localization. -/
structure AtomMap {A B : Type*} (WA : Appearing T A) (WB : Appearing T B) where
  map : (A → T) → (B → T)
  map_atom : ∀ α, WA.IsAtom α → WB.IsAtom (map α)
  map_extent : ∀ α, WA.IsAtom α → Appearing.extent (map α) = Appearing.extent α
  map_res : ∀ α, WA.IsAtom α → ∀ q, map (Appearing.res α q) = Appearing.res (map α) q

namespace Relation

variable {A B C : Type*} {WA : Appearing T A} {WB : Appearing T B} {WC : Appearing T C}

/-- Composition of relations. -/
def comp (σ : Relation WB WC) (ρ : Relation WA WB) : Relation WA WC where
  toFun := σ.toFun ∘ ρ.toFun
  map_E a := by simp [Function.comp, σ.map_E, ρ.map_E]
  map_loc a b p h := σ.map_loc _ _ p (ρ.map_loc a b p h)

/-- Two relations are **equivalent** if they agree up to atoms. -/
def Equiv (ρ ρ' : Relation WA WB) : Prop := ∀ a, WB.atomOf (ρ.toFun a) = WB.atomOf (ρ'.toFun a)

variable (ρ : Relation WA WB)

/-- Relations respect "prescribes the same atom" (uses P.8). -/
theorem atom_congr (hM : WA.Materialist) {a b : A} (h : WA.atomOf a = WA.atomOf b) :
    WB.atomOf (ρ.toFun a) = WB.atomOf (ρ.toFun b) := by
  rw [Appearing.P2] at h ⊢
  have h8 := ρ.P8 hM a b
  constructor
  · apply le_antisymm (by rw [ρ.map_E, h.1]; exact h8) (WB.Id_le_E_left _ _)
  · apply le_antisymm (by rw [ρ.map_E, h.2]; exact h8) (WB.Id_le_E_right _ _)

open Classical in
/-- The induced map on atoms: `Id(a, -) ↦ Id(ρ(a), -)`. -/
noncomputable def atomFun : (A → T) → (B → T) := fun α =>
  if h : WA.IsReal α then WB.atomOf (ρ.toFun (Classical.choose h)) else fun _ => ⊥

theorem atomFun_atomOf (hM : WA.Materialist) (a : A) :
    ρ.atomFun (WA.atomOf a) = WB.atomOf (ρ.toFun a) := by
  have h : WA.IsReal (WA.atomOf a) := ⟨a, rfl⟩
  rw [atomFun, dif_pos h]
  exact ρ.atom_congr hM (Classical.choose_spec h).symm

/-- A relation induces a morphism of sheaves of atoms. -/
noncomputable def toAtomMap (hM : WA.Materialist) : AtomMap WA WB where
  map := ρ.atomFun
  map_atom α hα := by
    obtain ⟨a, rfl⟩ := hM α hα
    rw [ρ.atomFun_atomOf hM]
    exact WB.atomOf_isAtom _
  map_extent α hα := by
    obtain ⟨a, rfl⟩ := hM α hα
    rw [ρ.atomFun_atomOf hM, WB.extent_atomOf, WA.extent_atomOf, ρ.map_E]
  map_res α hα q := by
    obtain ⟨a, rfl⟩ := hM α hα
    obtain ⟨c, hc⟩ := hM _ (WA.loc_isAtom a q)
    have hres : Appearing.res (WA.atomOf a) q = WA.atomOf c := hc
    rw [hres, ρ.atomFun_atomOf hM, ρ.atomFun_atomOf hM]
    exact ρ.map_loc a c q hc.symm

/-- Functoriality: composition of relations goes to composition of atom maps
(on atoms). -/
theorem toAtomMap_comp (hA : WA.Materialist) (hB : WB.Materialist) (σ : Relation WB WC)
    (α : A → T) (hα : WA.IsAtom α) :
    (σ.comp ρ).atomFun α = σ.atomFun (ρ.atomFun α) := by
  obtain ⟨a, rfl⟩ := hA α hα
  rw [(σ.comp ρ).atomFun_atomOf hA, ρ.atomFun_atomOf hA, σ.atomFun_atomOf hB]
  rfl

end Relation

namespace AtomMap

variable {A B : Type*} {WA : Appearing T A} {WB : Appearing T B} (φ : AtomMap WA WB)

/-- **Fullness**: every morphism of sheaves of atoms comes from a relation. -/
noncomputable def toRelation (hB : WB.Materialist) : Relation WA WB where
  toFun a := Classical.choose (hB _ (φ.map_atom _ (WA.atomOf_isAtom a)))
  map_E a := by
    have hs := Classical.choose_spec (hB _ (φ.map_atom _ (WA.atomOf_isAtom a)))
    rw [← WB.extent_atomOf, ← hs, φ.map_extent _ (WA.atomOf_isAtom a), WA.extent_atomOf]
  map_loc a b p h := by
    have hsa := Classical.choose_spec (hB _ (φ.map_atom _ (WA.atomOf_isAtom a)))
    have hsb := Classical.choose_spec (hB _ (φ.map_atom _ (WA.atomOf_isAtom b)))
    change WB.atomOf _ = Appearing.res (WB.atomOf _) p
    rw [← hsa, ← hsb]
    have hb : WA.atomOf b = Appearing.res (WA.atomOf a) p := h
    rw [hb, φ.map_res _ (WA.atomOf_isAtom a)]

theorem toRelation_spec (hB : WB.Materialist) (a : A) :
    WB.atomOf ((φ.toRelation hB).toFun a) = φ.map (WA.atomOf a) :=
  (Classical.choose_spec (hB _ (φ.map_atom _ (WA.atomOf_isAtom a)))).symm

end AtomMap

namespace Relation

variable {A B : Type*} {WA : Appearing T A} {WB : Appearing T B}

/-- **Faithfulness, first round trip**: relation → atom map → relation gives
back an equivalent relation. -/
theorem toRelation_toAtomMap (hA : WA.Materialist) (hB : WB.Materialist)
    (ρ : Relation WA WB) : ((ρ.toAtomMap hA).toRelation hB).Equiv ρ := fun a => by
  rw [AtomMap.toRelation_spec]
  exact ρ.atomFun_atomOf hA a

/-- **Second round trip**: atom map → relation → atom map is the original on
atoms. -/
theorem toAtomMap_toRelation (hA : WA.Materialist) (hB : WB.Materialist)
    (φ : AtomMap WA WB) (α : A → T) (hα : WA.IsAtom α) :
    ((φ.toRelation hB).toAtomMap hA).map α = φ.map α := by
  obtain ⟨a, rfl⟩ := hA α hα
  change (φ.toRelation hB).atomFun _ = _
  rw [(φ.toRelation hB).atomFun_atomOf hA, AtomMap.toRelation_spec]

/-- Equivalent relations induce the same atom map. -/
theorem atomFun_eq_of_equiv (hA : WA.Materialist) {ρ ρ' : Relation WA WB} (h : ρ.Equiv ρ')
    (α : A → T) (hα : WA.IsAtom α) : ρ.atomFun α = ρ'.atomFun α := by
  obtain ⟨a, rfl⟩ := hA α hα
  rw [ρ.atomFun_atomOf hA, ρ'.atomFun_atomOf hA, h a]

end Relation

/-- **Initial object, repaired.** Up to equivalence there is exactly one
relation from the one-point inexistent object to any object. -/
theorem point_initial_up_to_atoms {B : Type*} (WB : Appearing T B) (hB : WB.Materialist) :
    Nonempty (Relation (point (T := T)) WB) ∧
      ∀ ρ ρ' : Relation (point (T := T)) WB, ρ.Equiv ρ' := by
  obtain ⟨z, hz⟩ := WB.exists_inexistent hB
  have hnull := WB.inexistent_atom hz
  refine ⟨⟨⟨fun _ => z, fun _ => hz, fun _ _ p _ => ?_⟩⟩, fun ρ ρ' u => ?_⟩
  · funext y
    simp only [Appearing.loc, hnull, bot_inf_eq]
  · have h1 : WB.E (ρ.toFun u) = ⊥ := by rw [ρ.map_E]; rfl
    have h2 : WB.E (ρ'.toFun u) = ⊥ := by rw [ρ'.map_E]; rfl
    rw [WB.inexistent_atom h1, WB.inexistent_atom h2]

end LogicsOfWorlds
