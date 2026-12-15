/-
Being and Event, Appendix 8 (Meditation 36), "Every generic extension of a
quasi-complete situation is itself quasi-complete" (pp. 466–470), for the
calculus of names of `BeingAndEvent/Names.lean`.

Badiou verifies four points: `S(♀)` is denumerable, transitive, satisfies the
axioms expressible in one formula, and the schemas of separation and
replacement. The first two and the axiom of union are pure calculations on
names, "no use is made of forcing" (p. 469); they are checked here. The rest
(separation, powerset, replacement: the whole of ZFC in `S(♀)`) needs the
forcing relation inside a model, and comes from the library `ZFCForcing`
(`ZFCForcing.forcingExt_models_ZFC`, restated in `BeingAndEvent/Subject.lean`).

Findings:

1. "If S is denumerable so is S(♀)" (p. 467), transitivity (p. 467) and the
   union name `μ₄` (p. 468) check out (`countable_image_ref`,
   `isTransitive_image_ref`, `ref_unionName`). The union name needs both
   rules of correct parts: Rd1 for one inclusion, Rd2 for the other.
2. A slip in the proof of separation (p. 470): from `R♀(μ₃) ∈ R♀(μ₁)` "one can
   infer that `μ₃ ∈ Sna(μ₁)`". One cannot: names are not determined by their
   values (`sna_slip`). One can infer that `R♀(μ₃) = R♀(μ₅)` for some
   `μ₅ ∈ Sna(μ₁)` whose condition is in `♀` (`exists_sna_of_mem_ref`), and the
   argument goes through with `μ₅`.
-/
import BeingAndEvent.Names

universe u

namespace BeingAndEvent
namespace Name

variable {P : Type u}

/-- The index set of the pairs that make up a name. -/
def Idx : Name P → Type u
  | mk ι _ _ => ι

/-- The name in a pair of the nominal composition. -/
def child : (ν : Name P) → ν.Idx → Name P
  | mk _ μ _ => μ

/-- The condition in a pair of the nominal composition. -/
def cond : (ν : Name P) → ν.Idx → P
  | mk _ _ π => π

theorem mem_ref' {G : Set P} {ν : Name P} {x : ZFSet.{u}} :
    x ∈ ref G ν ↔ ∃ j, ν.cond j ∈ G ∧ ref G (ν.child j) = x := by
  cases ν
  exact mem_ref

/-- `Sna(μ)`: "the set of names which figure in the composition of the name
`μ`" (p. 469). -/
def sna (ν : Name P) : Set (Name P) := Set.range ν.child

/-! ### a. "If S is denumerable so is S(♀)" (p. 467) -/

/-- "Every element of `S(♀)` is the referential value of a name which belongs
to the situation `S`. Therefore there cannot be more elements in `S(♀)` than
there are names in `S`." -/
theorem countable_image_ref {𝒩 : Set (Name P)} (h𝒩 : 𝒩.Countable) (G : Set P) :
    (ref G '' 𝒩).Countable :=
  h𝒩.image _

/-! ### b. Transitivity (p. 467) -/

/-- If the names of the situation contain the names that figure in each of
them (as they do when `S` is transitive), the generic extension is transitive:
"`[α ∈ S(♀) & (β ∈ α)] → β ∈ S(♀)`". -/
theorem isTransitive_image_ref {𝒩 : Set (Name P)} (h𝒩 : ∀ ν ∈ 𝒩, sna ν ⊆ 𝒩) (G : Set P) :
    ∀ a ∈ ref G '' 𝒩, ∀ b ∈ a, b ∈ ref G '' 𝒩 := by
  rintro _ ⟨ν, hν, rfl⟩ b hb
  obtain ⟨j, -, rfl⟩ := mem_ref'.1 hb
  exact ⟨ν.child j, h𝒩 ν hν ⟨j, rfl⟩, rfl⟩

/-! ### d. The union name (p. 468) -/

section Union

variable [Preorder P]

/-- Badiou's union name:
`μ₄ = {<μ₃,π₃> / ∃<μ₂,π₁> ∈ μ₁ [(∃π₂)<μ₃,π₂> ∈ μ₂ & π₂ ⊂ π₃ & π₁ ⊂ π₃]}`. -/
def unionName : Name P → Name P
  | mk ι μ π =>
    mk {x : (Σ i : ι, (μ i).Idx) × P // (μ x.1.fst).cond x.1.snd ≤ x.2 ∧ π x.1.fst ≤ x.2}
      (fun x => (μ x.val.1.fst).child x.val.1.snd) fun x => x.val.2

/-- "If `R♀(μ₁) = α`, then `R♀(μ₄) = ∪α`" (p. 469), for every correct part. -/
theorem ref_unionName {G : Set P} (hG : IsCorrect G) (ν : Name P) :
    ref G (unionName ν) = ZFSet.sUnion (ref G ν) := by
  obtain ⟨ι, μ, π⟩ := ν
  ext x
  rw [ZFSet.mem_sUnion]
  constructor
  · rw [unionName, mem_ref]
    rintro ⟨⟨⟨⟨i, j⟩, r⟩, h₂, h₁⟩, hr, rfl⟩
    exact ⟨ref G (μ i), mem_ref.2 ⟨i, hG.rd1 hr h₁, rfl⟩,
      mem_ref'.2 ⟨j, hG.rd1 hr h₂, rfl⟩⟩
  · rintro ⟨z, hz, hx⟩
    obtain ⟨i, hi, rfl⟩ := mem_ref.1 hz
    obtain ⟨j, hj, rfl⟩ := mem_ref'.1 hx
    obtain ⟨r, hr, h₁, h₂⟩ := hG.rd2 _ hi _ hj
    rw [unionName, mem_ref]
    exact ⟨⟨⟨⟨i, j⟩, r⟩, h₂, h₁⟩, hr, rfl⟩

end Union

/-! ### e. The slip in the proof of separation (p. 470) -/

/-- What one can infer from `R♀(μ₃) ∈ R♀(μ₁)`: `R♀(μ₃)` is the value of a name
`μ₅ ∈ Sna(μ₁)` paired, in `μ₁`, with a condition of `♀`. -/
theorem exists_sna_of_mem_ref {G : Set P} {ν₁ ν₃ : Name P} (h : ref G ν₃ ∈ ref G ν₁) :
    ∃ j, ν₁.cond j ∈ G ∧ ν₁.child j ∈ sna ν₁ ∧ ref G (ν₁.child j) = ref G ν₃ :=
  let ⟨j, hj, he⟩ := mem_ref'.1 h; ⟨j, hj, ⟨j, rfl⟩, he⟩

/-- What one cannot infer: "apart from `R♀(μ₃) ∈ R♀(μ₁)`, one can infer that
`μ₃ ∈ Sna(μ₁)`" (p. 470). With `μ₁ = {⟨∅, π₀⟩}` and `μ₃ = {⟨∅, π⟩}` where
`π₀ ∈ ♀` and `π ∉ ♀`, `R♀(μ₃) = ∅ ∈ {∅} = R♀(μ₁)`, but `μ₃` is not the one name
`∅` that figures in `μ₁`. -/
theorem sna_slip {G : Set P} {π₀ π : P} (h₀ : π₀ ∈ G) (h : π ∉ G) :
    ref G (rankZero π) ∈ ref G (rankZero π₀) ∧ rankZero π ∉ sna (rankZero π₀) := by
  have hv : ref G (rankZero π) = ∅ := by
    ext x
    simp only [mem_ref_rankZero, ZFSet.notMem_empty, iff_false, not_and]
    exact fun hπ => absurd hπ h
  refine ⟨hv ▸ mem_ref_rankZero.2 ⟨h₀, rfl⟩, ?_⟩
  rintro ⟨j, hj⟩
  -- the only name in `Sna(μ₁)` is the empty name, indexed by `PEmpty`
  have hj' : mk PEmpty PEmpty.elim PEmpty.elim = rankZero π := hj
  rw [rankZero] at hj'
  have hι := (Name.mk.inj hj').1
  exact (cast hι.symm PUnit.unit).elim

end Name
end BeingAndEvent
