import LogicsOfWorlds.Functor

/-!
# Repairing the scholium: the sheaf of atoms

`Functor.lean` showed that Badiou's `F_A(p) = {x | Ex = p}` is not a
presheaf on elements, because localization `y ↦ y ⌠ q` picks out an atom,
not a unique element. The natural repair is to work with **atoms**
themselves. This file shows:

1. The atoms of `(A, Id)` of extent `p` form a presheaf on `T` under
   localization, and this presheaf **satisfies the sheaf condition** for
   territories (covers `Θ` with `ΣΘ = p`), with genuinely unique gluing.
2. **None of this needs the postulate of materialism.** Every `T`-set has a
   sheaf of atoms.
3. What the postulate adds is exactly that every section of this sheaf comes
   from an element of `A`. So the postulate says: *`A`, taken up to
   "prescribes the same atom", is the sheaf of its atoms.* In the standard
   theory of `T`-valued sets (Fourman–Scott) this is the condition of being a
   *complete* `T`-set, with atoms playing the role of singletons.

The sheaf condition is stated elementarily here (territories as covers of
the frame `T`), not via Mathlib's `CategoryTheory.Sites`; see `ROADMAP.md`.
-/

namespace LogicsOfWorlds

namespace Appearing

variable {T : Type*} [Order.Frame T] {A : Type*} (W : Appearing T A)

/-- The **extent** of a component, `Σ_x α(x)`. For a real atom `Id(a, -)`
this is the existence `Ea` (`extent_atomOf`). -/
def extent (α : A → T) : T := ⨆ x, α x

theorem extent_atomOf (a : A) : extent (W.atomOf a) = W.E a :=
  le_antisymm (iSup_le fun x => W.Id_le_E_left a x) (le_iSup (W.atomOf a) a)

theorem le_extent (α : A → T) (x : A) : α x ≤ extent α := le_iSup α x

/-- Sections over `p`: atoms of extent `p`. -/
def Sec (p : T) : Set (A → T) := {α | W.IsAtom α ∧ extent α = p}

/-- Restriction (localization) of a component to `q`: `x ↦ α(x) ∩ q`. -/
def res (α : A → T) (q : T) : A → T := fun x => α x ⊓ q

/-- Restriction maps sections over `p` to sections over `q ≤ p`. No
postulate is needed. -/
theorem res_mem {α : A → T} {p q : T} (hα : α ∈ W.Sec p) (hqp : q ≤ p) :
    res α q ∈ W.Sec q := by
  refine ⟨⟨fun x y => ?_, fun x y => ?_⟩, ?_⟩
  · simp only [res]
    calc α x ⊓ q ⊓ W.Id x y = (α x ⊓ W.Id x y) ⊓ q := by ac_rfl
      _ ≤ α y ⊓ q := inf_le_inf_right q (hα.1.ax1 x y)
  · exact (inf_le_inf inf_le_left inf_le_left).trans (hα.1.ax2 x y)
  · simp only [extent, res]
    rw [← iSup_inf_eq]
    change extent α ⊓ q = q
    rw [hα.2, inf_eq_right.mpr hqp]

/-- Functoriality: `res p` is the identity on `Sec p`, and restrictions
compose (Badiou's lemma B). -/
theorem res_self {α : A → T} {p : T} (hα : α ∈ W.Sec p) : res α p = α := by
  funext x
  exact inf_eq_left.mpr (hα.2 ▸ le_extent α x)

theorem res_res (α : A → T) (q q' : T) : res (res α q) q' = res α (q ⊓ q') := by
  funext x; simp only [res, inf_assoc]

/-- **Sheaf condition for the presheaf of atoms.** Let `Θ` be a territory of
`p` and `s` a matching family: `s q ∈ Sec q` for `q ∈ Θ`, and
`s q ⌠ q' = s q' ⌠ q`. Then there is exactly one section over `p` restricting
to each `s q`. No postulate is used. -/
theorem sheaf_condition (Θ : Set T) (s : T → A → T)
    (hs : ∀ q ∈ Θ, s q ∈ W.Sec q)
    (hmatch : ∀ q ∈ Θ, ∀ q' ∈ Θ, res (s q) q' = res (s q') q) :
    ∃! g, g ∈ W.Sec (sSup Θ) ∧ ∀ q ∈ Θ, res g q = s q := by
  obtain ⟨g, hg⟩ : ∃ g : A → T, g = fun x => ⨆ q ∈ Θ, s q x := ⟨_, rfl⟩
  have hle : ∀ q ∈ Θ, ∀ x, s q x ≤ q := fun q hq x => (le_extent (s q) x).trans (hs q hq).2.le
  -- Gluing restricts correctly.
  have hres : ∀ q ∈ Θ, res g q = s q := fun q hq => by
    funext x
    simp only [res, hg]
    rw [iSup₂_inf_eq]
    apply le_antisymm
    · refine iSup₂_le fun q' hq' => ?_
      -- s q' x ∩ q = s q x ∩ q' ≤ s q x
      have := congrFun (hmatch q' hq' q hq) x
      simp only [res] at this
      rw [this]; exact inf_le_left
    · exact le_iSup₂_of_le q hq (le_inf le_rfl (hle q hq x))
  refine ⟨g, ⟨⟨⟨fun x y => ?_, fun x y => ?_⟩, ?_⟩, hres⟩, ?_⟩
  · simp only [hg]
    rw [iSup₂_inf_eq]
    exact iSup₂_mono fun q hq => (hs q hq).1.ax1 x y
  · simp only [hg]
    rw [iSup₂_inf_eq]
    refine iSup₂_le fun q hq => ?_
    rw [inf_iSup₂_eq]
    refine iSup₂_le fun q' hq' => ?_
    -- s q x ∩ s q' y = (s q x ∩ q') ∩ s q' y = (s q' x ∩ q) ∩ s q' y
    have hm := congrFun (hmatch q hq q' hq') x
    simp only [res] at hm
    calc s q x ⊓ s q' y = (s q x ⊓ q') ⊓ s q' y := by
          rw [inf_assoc, inf_eq_right.mpr (hle q' hq' y)]
      _ = (s q' x ⊓ q) ⊓ s q' y := by rw [hm]
      _ ≤ s q' x ⊓ s q' y := inf_le_inf_right _ inf_le_left
      _ ≤ W.Id x y := (hs q' hq').1.ax2 x y
  · simp only [extent, hg]
    rw [iSup_comm]
    rw [sSup_eq_iSup]
    refine iSup_congr fun q => ?_
    rw [iSup_comm]
    exact iSup_congr fun hq => (hs q hq).2
  · rintro h ⟨hsec, hh⟩
    funext x
    calc h x = h x ⊓ sSup Θ := (inf_eq_left.mpr ((le_extent h x).trans hsec.2.le)).symm
      _ = ⨆ q ∈ Θ, h x ⊓ q := by rw [inf_sSup_eq]
      _ = ⨆ q ∈ Θ, s q x := iSup_congr fun q => iSup_congr fun hq => congrFun (hh q hq) x
      _ = g x := by rw [hg]

/-- **What the postulate adds.** Under the postulate of materialism every
section over `p` is `Id(a, -)` for some `a` with `Ea = p`; that is, the
existential stratum `F_A(p)`, taken up to same atom, *is* `Sec p`. -/
theorem materialist_iff_sections :
    W.Materialist ↔ ∀ p, ∀ α ∈ W.Sec p, ∃ a ∈ W.F p, α = W.atomOf a := by
  constructor
  · intro hM p α hα
    obtain ⟨a, rfl⟩ := hM α hα.1
    exact ⟨a, by change W.E a = p; rw [← W.extent_atomOf]; exact hα.2, rfl⟩
  · intro h α hα
    obtain ⟨a, -, ha⟩ := h (extent α) α ⟨hα, rfl⟩
    exact ⟨a, ha⟩

/-- Conversely, every element gives a section over its existence. -/
theorem atomOf_mem_Sec (a : A) : W.atomOf a ∈ W.Sec (W.E a) :=
  ⟨W.atomOf_isAtom a, W.extent_atomOf a⟩

end Appearing

end LogicsOfWorlds
