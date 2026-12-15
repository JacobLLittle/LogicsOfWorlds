/-
Being and Event, Meditations 33–34: conditions, correct parts, dominations,
generic parts, and the existence of the indiscernible.

Badiou's set of conditions `©` carries an order: `π₁ ⊆ π₂` means "`π₂`
dominates `π₁`" (it is an extension of `π₁`, it says more). We write this as
`π₁ ≤ π₂` in a preorder `P`. Badiou's principles (p. 364–365):

* c. two conditions are *compatible* if a third dominates both;
* d. every condition is dominated by two incompatible conditions
  (the principle of choice).

A *correct* part obeys Rd1 (closed under dominated conditions) and Rd2 (any
two of its conditions are dominated by a third in it). A *domination* is a
set `D` such that every condition outside `D` is dominated by one inside it.
A correct part is *generic* for a situation `S` if it meets every domination
that belongs to `S`.

We model "the parts of `©` that belong to `S`" by an arbitrary family
`𝓜 : Set (Set P)`. Badiou uses one property of it: the exterior `© − ♀` of a
part in `S` is in `S` too.
-/
import Mathlib.Order.Ideal
import Mathlib.Data.Set.Countable

namespace BeingAndEvent
open Set

variable {P : Type*} [Preorder P]

/-- Badiou's compatibility: a third condition dominates both. -/
def Compatible (p q : P) : Prop := ∃ r, p ≤ r ∧ q ≤ r

/-- Principle d: every condition is dominated by two incompatible conditions. -/
def ChoicePrinciple (P : Type*) [Preorder P] : Prop :=
  ∀ p : P, ∃ q r, p ≤ q ∧ p ≤ r ∧ ¬ Compatible q r

/-- A correct part of the conditions (rules Rd1 and Rd2). -/
structure IsCorrect (G : Set P) : Prop where
  rd1 : ∀ ⦃p q⦄, p ∈ G → q ≤ p → q ∈ G
  rd2 : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, p ≤ r ∧ q ≤ r

/-- A domination: every condition outside `D` is dominated by one inside `D`. -/
def IsDomination (D : Set P) : Prop := ∀ p, p ∉ D → ∃ q ∈ D, p ≤ q

/-- Badiou's dominations are what order theory calls cofinal (dense) sets. -/
theorem isDomination_iff_isCofinal {D : Set P} : IsDomination D ↔ IsCofinal D := by
  constructor
  · intro h p
    by_cases hp : p ∈ D
    · exact ⟨p, hp, le_rfl⟩
    · exact h p hp
  · intro h p _
    exact h p

/-- `G` is generic for the situation whose parts of `©` are `𝓜`. -/
structure IsGeneric (𝓜 : Set (Set P)) (G : Set P) : Prop extends IsCorrect G where
  meets : ∀ D ∈ 𝓜, IsDomination D → (D ∩ G).Nonempty

/-! ### "The empty set belongs to every correct set" (p. 366)

Badiou: "A consequence of the rule is that `∅`, the empty set, belongs to every
correct set ... `∅` is dominated by every condition." Read literally, the empty
part satisfies Rd1 and Rd2 vacuously, and does not contain `∅`. The claim
holds for non-empty correct parts, and generic parts are non-empty. -/

theorem isCorrect_empty : IsCorrect (∅ : Set P) :=
  ⟨fun _ _ h => h.elim, fun _ h => h.elim⟩

theorem not_bot_mem_empty [OrderBot P] : (⊥ : P) ∉ (∅ : Set P) := notMem_empty _

theorem IsCorrect.bot_mem [OrderBot P] {G : Set P} (hG : IsCorrect G) (hne : G.Nonempty) :
    (⊥ : P) ∈ G :=
  let ⟨_, hp⟩ := hne
  hG.rd1 hp bot_le

/-- Rule Rd2 makes the conditions of a correct part pairwise compatible
(p. 462: "all of the conditions of a correct part are compatible"). -/
theorem IsCorrect.compatible {G : Set P} (hG : IsCorrect G) {p q : P} (hp : p ∈ G)
    (hq : q ∈ G) : Compatible p q :=
  let ⟨r, _, hpr, hqr⟩ := hG.rd2 p hp q hq; ⟨r, hpr, hqr⟩

/-- A part generic for a larger family of parts is generic for a smaller one. -/
theorem IsGeneric.mono {𝓜 𝓝 : Set (Set P)} {G : Set P} (h : IsGeneric 𝓝 G) (h𝓜 : 𝓜 ⊆ 𝓝) :
    IsGeneric 𝓜 G :=
  ⟨h.toIsCorrect, fun D hD => h.meets D (h𝓜 hD)⟩

/-- A generic part is non-empty as soon as the situation contains the whole
of `©` (which is a domination). -/
theorem IsGeneric.nonempty {𝓜 : Set (Set P)} {G : Set P} (h : IsGeneric 𝓜 G)
    (huniv : (univ : Set P) ∈ 𝓜) : G.Nonempty := by
  obtain ⟨p, -, hp⟩ := h.meets univ huniv fun p hp => (hp (mem_univ p)).elim
  exact ⟨p, hp⟩

/-! ### The indiscernible does not exist in the situation (Meditation 34, §1) -/

/-- Under the principle of choice, the exterior of a correct part is a
domination (p. 367–368, 372). -/
theorem IsCorrect.compl_isDomination (hP : ChoicePrinciple P) {G : Set P} (hG : IsCorrect G) :
    IsDomination Gᶜ := by
  intro p hp
  obtain ⟨q, r, hpq, hpr, hqr⟩ := hP p
  by_cases hq : q ∈ G
  · by_cases hr : r ∈ G
    · obtain ⟨s, -, hqs, hrs⟩ := hG.rd2 q hq r hr
      exact (hqr ⟨s, hqs, hrs⟩).elim
    · exact ⟨r, hr, hpr⟩
  · exact ⟨q, hq, hpq⟩

/-- **A generic part is not an element of the situation** (p. 372): if the
situation contains the exterior of each of its parts, no generic part
belongs to it. -/
theorem IsGeneric.notMem (hP : ChoicePrinciple P) {𝓜 : Set (Set P)}
    (h𝓜 : ∀ S ∈ 𝓜, Sᶜ ∈ 𝓜) {G : Set P} (hG : IsGeneric 𝓜 G) : G ∉ 𝓜 := by
  intro hmem
  obtain ⟨p, hpc, hp⟩ := hG.meets Gᶜ (h𝓜 G hmem) (hG.toIsCorrect.compl_isDomination hP)
  exact hpc hp

/-- The same in Badiou's language of discernment: a generic part is not
discerned by any property from a stock of properties closed under negation
(p. 368–370). -/
theorem IsGeneric.not_discernible (hP : ChoicePrinciple P) (L : Set (P → Prop))
    (hL : ∀ φ ∈ L, (fun p => ¬ φ p) ∈ L) {G : Set P}
    (hG : IsGeneric ((fun φ => {p | φ p}) '' L) G) : ∀ φ ∈ L, G ≠ {p | φ p} := by
  intro φ hφ hGφ
  refine hG.notMem hP ?_ ⟨φ, hφ, hGφ.symm⟩
  rintro S ⟨ψ, hψ, rfl⟩
  exact ⟨fun p => ¬ ψ p, hL ψ hψ, rfl⟩

/-- "For an inhabitant of S, it seems that God alone can be indiscernible"
(p. 372): relative to the absolute state, with every part of `©` available,
there is no generic part at all. -/
theorem no_absolute_generic (hP : ChoicePrinciple P) (G : Set P) : ¬ IsGeneric univ G :=
  fun hG => hG.notMem hP (fun _ _ => mem_univ _) (mem_univ G)

/-! ### The indiscernible exists for the ontologist (Meditation 34, §2)

If the situation is denumerable, its dominations can be listed `D₁, D₂, …`
and Badiou's recurrence produces a generic part. This is the
Rasiowa–Sikorski lemma; Mathlib's `Order.sequenceOfCofinals` is exactly
Badiou's sequence `π₀ ⊆ π₁ ⊆ …`. -/

/-- An order ideal (Mathlib) is a correct part (Badiou). -/
theorem Order.Ideal.isCorrect (I : Order.Ideal P) : IsCorrect (I : Set P) :=
  ⟨fun _ _ hp hqp => I.lower hqp hp, fun p hp q hq => I.directed p hp q hq⟩

/-- **The ontological coup de théâtre: the indiscernible exists.** For any
denumerable situation and any condition `π₀`, there is a generic part
containing `π₀`. -/
theorem exists_generic {𝓜 : Set (Set P)} (h𝓜 : 𝓜.Countable) (p₀ : P) :
    ∃ G : Set P, IsGeneric 𝓜 G ∧ p₀ ∈ G := by
  let ι := {D : 𝓜 // IsDomination (D : Set P)}
  have : Countable 𝓜 := h𝓜.to_subtype
  have : Countable ι := inferInstance
  let _ : Encodable ι := Encodable.ofCountable ι
  let 𝒟 : ι → Order.Cofinal P := fun D => ⟨D.val.val, isDomination_iff_isCofinal.1 D.property⟩
  let I := Order.idealOfCofinals p₀ 𝒟
  refine ⟨I, ⟨Order.Ideal.isCorrect I, fun D hD hdom => ?_⟩, Order.mem_idealOfCofinals p₀ 𝒟⟩
  obtain ⟨x, hxD, hxI⟩ := Order.cofinal_meets_idealOfCofinals p₀ 𝒟 ⟨⟨D, hD⟩, hdom⟩
  exact ⟨x, hxD, hxI⟩

/-- Putting both halves together: for a denumerable situation closed under
exteriors, with conditions obeying the principle of choice, there is a part
of `©` that is generic and is not an element of the situation. -/
theorem exists_indiscernible (hP : ChoicePrinciple P) {𝓜 : Set (Set P)} (h𝓜 : 𝓜.Countable)
    (hc : ∀ S ∈ 𝓜, Sᶜ ∈ 𝓜) (p₀ : P) : ∃ G : Set P, IsGeneric 𝓜 G ∧ p₀ ∈ G ∧ G ∉ 𝓜 := by
  obtain ⟨G, hG, hp⟩ := exists_generic h𝓜 p₀
  exact ⟨G, hG, hp, hG.notMem hP hc⟩

end BeingAndEvent
