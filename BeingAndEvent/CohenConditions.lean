/-
Being and Event, Meditation 36, Sections 4–6, and Appendices 9–12
(pp. 420–429, 470–479): Cohen's conditions made of triplets, the absenting of a
cardinal, and the antichain criterion for the maintenance of cardinals.

Everything in this file is about conditions and generic parts seen from the
outside, by the ontologist for whom the situation is denumerable. The
statements made *inside* a generic extension (`|p(ω₀)| ≥ δ` is veridical in
`S(♀)`, the cardinals are maintained) are proved in `BeingAndEvent/Subject.lean`
with the forcing library `ZFCForcing`.

Findings:

1. Appendices 9 and 10 check out. The sets `D_γ`, `D_{γ₁γ₂}` (App. 9) and the
   two families of App. 10 are dominations, and a generic part yields `δ`
   distinct non-empty parts of `ω₀` (`exists_generic_parts`), resp. a function
   of `ω₀` onto `δ` (`CCond.exists_generic_onto`).
2. Appendix 11's construction does not work as written. The sets `©(βγ)` are
   pairwise "incompatible" only for one and the same `β`. For different `β`
   they contain compatible conditions, already in the collapse of App. 10
   (`CCond.appendix11_gap`). The conclusion survives by a counting argument
   (`card_le_mul_of_cover`, `not_cover_of_countable_antichains`).
3. Appendix 12's proof by induction on the length of conditions is correct
   (`TCond.antichain_countable`), and works for any set of "keys", not
   only `δ × ω₀`.
4. Appendix 12's infinite antichain needs fresh triplets: "an indeterminate
   triplet compatible with `γ̄₀, …, γ̄_{n−1}`" may be `γ̄_{n−1}` itself, and then
   `π_{n+1}` is not a condition (`printed_antichain_slip`). With fresh keys the
   construction works (`exists_infinite_antichain`).
-/
import BeingAndEvent.Generic
import Mathlib.SetTheory.Cardinal.Arithmetic

universe u

namespace BeingAndEvent
open Set

/-- Badiou's antichains: "Let's term antichain any set of pair by pair
incompatible conditions" (p. 425). -/
def PairwiseIncompatible {P : Type*} [Preorder P] (A : Set P) : Prop :=
  A.Pairwise fun p q => ¬ Compatible p q

/-! ### Conditions made of triplets (Section 4, Appendices 9 and 12) -/

/-- Badiou's conditions of Section 4 and Appendix 12: finite sets of triplets
`⟨k, x⟩`, where the *key* `k` stands for Badiou's pair `⟨γ, n⟩` (`γ ∈ δ`,
`n ∈ ω₀`) and the mark `x` is 0 (`false`) or 1 (`true`), with the rule that
"in the same condition π, α and n being fixed, one cannot simultaneously have
the triplet `<α,n,0>` and the triplet `<α,n,1>`" (p. 477). -/
@[ext] structure TCond (K : Type u) where
  /-- The triplets of the condition. -/
  trip : Finset (K × Bool)
  /-- Never both `⟨k,0⟩` and `⟨k,1⟩`. -/
  rule : ∀ k, (k, false) ∈ trip → (k, true) ∉ trip

namespace TCond

variable {K : Type u}

/-- A condition dominates another when it contains it. -/
instance : PartialOrder (TCond K) where
  le p q := p.trip ⊆ q.trip
  le_refl p := Finset.Subset.refl p.trip
  le_trans _ _ _ h₁ h₂ := Finset.Subset.trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := TCond.ext (Finset.Subset.antisymm h₁ h₂)

theorem le_iff {p q : TCond K} : p ≤ q ↔ p.trip ⊆ q.trip := Iff.rfl

/-- The empty condition. -/
instance : OrderBot (TCond K) where
  bot := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _)⟩
  bot_le p := Finset.empty_subset p.trip

theorem flip_notMem (p : TCond K) {k : K} {b : Bool} (h : (k, b) ∈ p.trip) :
    (k, !b) ∉ p.trip := by
  cases b
  · exact p.rule k h
  · exact fun h' => p.rule k h' h

/-- The condition made of a single triplet. -/
def single (k : K) (b : Bool) : TCond K :=
  ⟨{(k, b)}, fun _ h₀ h₁ => by
    rw [Finset.mem_singleton] at h₀ h₁
    exact Bool.false_ne_true ((congrArg Prod.snd h₀).trans (congrArg Prod.snd h₁).symm)⟩

theorem single_le_iff {k : K} {b : Bool} {p : TCond K} : single k b ≤ p ↔ (k, b) ∈ p.trip :=
  Finset.singleton_subset_iff

/-- Add the triplet `⟨k, b⟩` to a condition that does not contain `⟨k, !b⟩`. -/
def add [DecidableEq K] (p : TCond K) (k : K) (b : Bool) (h : (k, !b) ∉ p.trip) : TCond K :=
  ⟨insert (k, b) p.trip, fun k' h₀ h₁ => by
    rw [Finset.mem_insert] at h₀ h₁
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
    · exact Bool.false_ne_true ((congrArg Prod.snd h₀).trans (congrArg Prod.snd h₁).symm)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
      exact h h₁
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      exact h h₀
    · exact p.rule k' h₀ h₁⟩

theorem le_add [DecidableEq K] (p : TCond K) (k : K) (b : Bool) (h : (k, !b) ∉ p.trip) :
    p ≤ p.add k b h :=
  Finset.subset_insert _ _

theorem mem_add_self [DecidableEq K] (p : TCond K) (k : K) (b : Bool) (h : (k, !b) ∉ p.trip) :
    (k, b) ∈ (p.add k b h).trip :=
  Finset.mem_insert_self _ _

/-- Badiou's incompatibility (p. 477): "two conditions are incompatible if one
contains a triplet `<α,n,0>` and the other a triplet `<α,n,1>`". -/
theorem incompatible_iff {p q : TCond K} :
    ¬ Compatible p q ↔ ∃ k b, (k, b) ∈ p.trip ∧ (k, !b) ∈ q.trip := by
  classical
  constructor
  · intro h
    by_contra h'
    push Not at h'
    refine h ⟨⟨p.trip ∪ q.trip, fun k h₀ h₁ => ?_⟩, Finset.subset_union_left,
      Finset.subset_union_right⟩
    rw [Finset.mem_union] at h₀ h₁
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
    · exact p.rule k h₀ h₁
    · exact h' k false h₀ h₁
    · exact h' k true h₁ h₀
    · exact q.rule k h₀ h₁
  · rintro ⟨k, b, hp, hq⟩ ⟨r, hpr, hqr⟩
    exact r.flip_notMem (hpr hp) (hqr hq)

/-- Remove a triplet from a condition. -/
def erase [DecidableEq K] (p : TCond K) (t : K × Bool) : TCond K :=
  ⟨p.trip.erase t, fun k h₀ h₁ =>
    p.rule k (Finset.mem_of_mem_erase h₀) (Finset.mem_of_mem_erase h₁)⟩

/-- Two incompatible conditions with a common triplet stay incompatible when
it is removed from both: "they cannot be so due to their common element. If
we remove this element from all of them we obtain pair by pair incompatible
conditions" (p. 478). -/
theorem incompatible_erase [DecidableEq K] {p q : TCond K} {t : K × Bool} (hp : t ∈ p.trip)
    (hq : t ∈ q.trip) (h : ¬ Compatible p q) : ¬ Compatible (p.erase t) (q.erase t) := by
  obtain ⟨k, b, hk, hk'⟩ := incompatible_iff.1 h
  refine incompatible_iff.2 ⟨k, b, Finset.mem_erase.2 ⟨?_, hk⟩, Finset.mem_erase.2 ⟨?_, hk'⟩⟩
  · rintro rfl
    exact q.flip_notMem hq hk'
  · rintro rfl
    exact p.flip_notMem hk hp

/-! #### Appendix 12: every antichain is denumerable -/

/-- The induction of Appendix 12 (pp. 477–479): an antichain whose conditions
all have the same length is denumerable. For length `n + 1`, fix a condition
`π` of the antichain; every other condition contains the reverse of some
triplet of `π`; the conditions containing the reverse of a given triplet,
with that triplet removed, form an antichain of length `n`. -/
theorem countable_of_card (n : ℕ) :
    ∀ A : Set (TCond K), PairwiseIncompatible A → (∀ π ∈ A, π.trip.card = n) →
      A.Countable := by
  classical
  induction n with
  | zero =>
    intro A _ hA
    refine (countable_singleton (⊥ : TCond K)).mono fun π hπ => ?_
    exact TCond.ext (Finset.card_eq_zero.1 (hA π hπ))
  | succ n ih =>
    intro A hA hcard
    rcases A.eq_empty_or_nonempty with rfl | ⟨π, hπ⟩
    · exact countable_empty
    -- the piece of the antichain attached to the triplet `t` of `π`
    let piece : K × Bool → Set (TCond K) := fun t => {σ | σ ∈ A ∧ (t.1, !t.2) ∈ σ.trip}
    have hcover : A ⊆ {π} ∪ ⋃ t ∈ (π.trip : Set (K × Bool)), piece t := by
      intro σ hσ
      by_cases he : σ = π
      · exact Or.inl he
      · obtain ⟨k, b, hk, hk'⟩ := incompatible_iff.1 (hA hπ hσ (Ne.symm he))
        exact Or.inr (mem_biUnion (x := (k, b)) hk ⟨hσ, hk'⟩)
    have hpiece : ∀ t ∈ (π.trip : Set (K × Bool)), (piece t).Countable := by
      intro t _
      have hinj : InjOn (fun σ : TCond K => σ.erase (t.1, !t.2)) (piece t) := by
        intro σ₁ h₁ σ₂ h₂ he
        apply TCond.ext
        have h' : σ₁.trip.erase (t.1, !t.2) = σ₂.trip.erase (t.1, !t.2) :=
          congrArg TCond.trip he
        rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, h']
      refine (mapsTo_image _ _).countable_of_injOn hinj (ih _ ?_ ?_)
      · rintro _ ⟨σ₁, h₁, rfl⟩ _ ⟨σ₂, h₂, rfl⟩ hne
        have hne' : σ₁ ≠ σ₂ := fun h => hne (h ▸ rfl)
        exact incompatible_erase h₁.2 h₂.2 (hA h₁.1 h₂.1 hne')
      · rintro _ ⟨σ, hσ, rfl⟩
        change (σ.trip.erase _).card = n
        rw [Finset.card_erase_of_mem hσ.2, hcard σ hσ.1]
        rfl
    exact ((countable_singleton π).union
      ((Finset.countable_toSet π.trip).biUnion hpiece)).mono hcover

/-- **Appendix 12: every antichain of Cohen's conditions is denumerable.**
"When the conditions are made up of such triplets, an antichain of
incompatible conditions cannot possess, in S, a cardinality superior to `ω₀`:
any antichain is at the most denumerable" (p. 426). This holds whatever the
set of keys. -/
theorem antichain_countable {A : Set (TCond K)} (hA : PairwiseIncompatible A) :
    A.Countable := by
  have hA' : A = ⋃ n : ℕ, {π | π ∈ A ∧ π.trip.card = n} := by
    ext π
    simp
  rw [hA']
  exact countable_iUnion fun n =>
    countable_of_card n _ (Set.Pairwise.mono (fun _ h => h.1) hA) fun _ h => h.2

/-- The same, as a cardinal bound. -/
theorem antichain_card_le {A : Set (TCond K)} (hA : PairwiseIncompatible A) :
    Cardinal.mk A ≤ Cardinal.aleph0 :=
  Cardinal.le_aleph0_iff_set_countable.2 (antichain_countable hA)

/-! #### Appendix 12: an infinite antichain -/

/-- Badiou's antichain (p. 479), `π_n = {γ̄₀, …, γ̄_{n−1}, γ_n}`, built with
distinct keys `k₀, k₁, …`: `γ_i = ⟨k_i, 1⟩` and `γ̄_i = ⟨k_i, 0⟩`. -/
def stair [DecidableEq K] (k : ℕ ↪ K) (n : ℕ) : TCond K :=
  ⟨insert (k n, true) ((Finset.range n).image fun i => (k i, false)), fun j h₀ h₁ => by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, Prod.mk.injEq,
      Bool.false_eq_true, and_false, false_or, and_true, exists_false, or_false] at h₀ h₁
    obtain ⟨i, hi, rfl⟩ := h₀
    exact absurd (k.injective h₁) (Nat.ne_of_lt hi)⟩

theorem stair_incompatible [DecidableEq K] (k : ℕ ↪ K) {m n : ℕ} (h : m < n) :
    ¬ Compatible (stair k m) (stair k n) :=
  incompatible_iff.2 ⟨k m, true, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨m, Finset.mem_range.2 h, rfl⟩)⟩

/-- "Each condition `π_n` is incompatible with all the others" (p. 479). -/
theorem stair_pairwiseIncompatible [DecidableEq K] (k : ℕ ↪ K) :
    PairwiseIncompatible (range (stair k)) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  rcases lt_trichotomy m n with h | rfl | h
  · exact stair_incompatible k h
  · exact absurd rfl hne
  · intro hc
    exact stair_incompatible k h (let ⟨r, h₁, h₂⟩ := hc; ⟨r, h₂, h₁⟩)

/-- **"Does an antichain of the cardinality `ω₀` exist? The response is
positive"** (p. 479): with infinitely many keys there is an infinite antichain. -/
theorem exists_infinite_antichain [Infinite K] :
    ∃ A : Set (TCond K), PairwiseIncompatible A ∧ A.Infinite := by
  classical
  let k := Infinite.natEmbedding K
  refine ⟨range (stair k), stair_pairwiseIncompatible k, infinite_range_of_injective ?_⟩
  intro m n he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact stair_incompatible k h (he ▸ ⟨stair k m, le_rfl, le_rfl⟩)
  · exact stair_incompatible k h (he ▸ ⟨stair k m, le_rfl, le_rfl⟩)

/-- **The slip in the printed example** (p. 479): "`π_n = {γ̄₀, …, γ̄_{n−1}, γ_n}`
where `γ_n` is an indeterminate triplet compatible with `γ̄₀, …, γ̄_{n−1}`".
Take `γ₁ = γ̄₀`: it is compatible with `γ̄₀` (it is `γ̄₀`), and then `π₂` would
contain `γ̄₀` and `γ̄₁ = γ₀`, which no condition does. The triplets must be
fresh, as in `stair`. -/
theorem printed_antichain_slip (k : K) (b : Bool) :
    Compatible (single k (!b)) (single k (!b)) ∧
      ¬ ∃ π : TCond K, (k, !b) ∈ π.trip ∧ (k, !!b) ∈ π.trip :=
  ⟨⟨single k (!b), le_rfl, le_rfl⟩, fun ⟨π, h₁, h₂⟩ => π.flip_notMem h₁ h₂⟩

end TCond

/-! ### Appendix 9: `δ` distinct parts of `ω₀` -/

namespace TCond

variable {Γ : Type u}

/-- The part `γ(n)` of `ω₀` attached to `γ ∈ δ` (p. 422): `n ∈ γ(n)` iff
`{<γ,n,1>} ∈ ♀`. -/
def part (G : Set (TCond (Γ × ℕ))) (γ : Γ) : Set ℕ := {n | single (γ, n) true ∈ G}

/-- "If a condition π of ♀ has such a triplet as an element, the singleton of
this triplet ... belongs to ♀ if π belongs to it (rule Rd1)" (p. 422). -/
theorem mem_part {G : Set (TCond (Γ × ℕ))} (hG : IsCorrect G) {π : TCond (Γ × ℕ)}
    (hπ : π ∈ G) {γ : Γ} {n : ℕ} (h : ((γ, n), true) ∈ π.trip) : n ∈ part G γ :=
  hG.rd1 hπ (single_le_iff.2 h)

/-- A whole number that "does not figure in any of the triplets which make up
π₁" (p. 471). -/
theorem exists_fresh_nat (π : TCond (Γ × ℕ)) : ∃ n, ∀ γ b, ((γ, n), b) ∉ π.trip := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (π.trip.image fun t => t.1.2)
  exact ⟨n, fun γ b h => hn (Finset.mem_image.2 ⟨_, h, rfl⟩)⟩

/-- `D_γ = {π / (∃n)[<γ,n,1> ∈ π]}` (p. 471). -/
def domD (γ : Γ) : Set (TCond (Γ × ℕ)) := {π | ∃ n, ((γ, n), true) ∈ π.trip}

/-- "It so happens that `D_γ` is a domination" (p. 471). -/
theorem domD_isDomination (γ : Γ) : IsDomination (domD γ) := by
  classical
  intro π _
  obtain ⟨n, hn⟩ := exists_fresh_nat π
  exact ⟨π.add (γ, n) true (hn γ _), ⟨n, mem_add_self _ _ _ _⟩, le_add _ _ _ _⟩

/-- "None of the sets `γ(n)` is void" (p. 471). -/
theorem part_nonempty {𝓜 : Set (Set (TCond (Γ × ℕ)))} {G : Set (TCond (Γ × ℕ))}
    (hG : IsGeneric 𝓜 G) (γ : Γ) (hD : domD γ ∈ 𝓜) : (part G γ).Nonempty := by
  obtain ⟨π, ⟨n, hn⟩, hπ⟩ := hG.meets _ hD (domD_isDomination γ)
  exact ⟨n, mem_part hG.toIsCorrect hπ hn⟩

/-- `D_{γ₁γ₂}` (p. 472): the conditions containing, for some `n`, `<γ₁,n,1>` and
`<γ₂,n,0>`, or `<γ₂,n,1>` and `<γ₁,n,0>`. -/
def domD₂ (γ₁ γ₂ : Γ) : Set (TCond (Γ × ℕ)) :=
  {π | ∃ n, (((γ₁, n), true) ∈ π.trip ∧ ((γ₂, n), false) ∈ π.trip) ∨
    (((γ₂, n), true) ∈ π.trip ∧ ((γ₁, n), false) ∈ π.trip)}

/-- "The set of conditions `D_{γ₁γ₂}` is a domination" (p. 472). -/
theorem domD₂_isDomination {γ₁ γ₂ : Γ} (h : γ₁ ≠ γ₂) : IsDomination (domD₂ γ₁ γ₂) := by
  classical
  intro π _
  obtain ⟨n, hn⟩ := exists_fresh_nat π
  have h₂ : ((γ₂, n), !false) ∉ (π.add (γ₁, n) true (hn γ₁ _)).trip := by
    intro h'
    rcases Finset.mem_insert.1 h' with h' | h'
    · exact h (congrArg (fun t : (Γ × ℕ) × Bool => t.1.1) h').symm
    · exact hn γ₂ _ h'
  refine ⟨(π.add (γ₁, n) true (hn γ₁ _)).add (γ₂, n) false h₂, ⟨n, Or.inl ⟨?_, ?_⟩⟩, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact Finset.mem_insert_self _ _
  · exact (le_add _ _ _ _).trans (le_add _ _ _ _)

/-- "If `γ₁ ≠ γ₂`, then `γ₁(n) ≠ γ₂(n)`" (p. 472): a condition of `D_{γ₁γ₂}` in
the generic part "separates `γ₁` and `γ₂`". -/
theorem part_ne {𝓜 : Set (Set (TCond (Γ × ℕ)))} {G : Set (TCond (Γ × ℕ))}
    (hG : IsGeneric 𝓜 G) {γ₁ γ₂ : Γ} (h : γ₁ ≠ γ₂) (hD : domD₂ γ₁ γ₂ ∈ 𝓜) :
    part G γ₁ ≠ part G γ₂ := by
  obtain ⟨π, ⟨n, hn⟩, hπ⟩ := hG.meets _ hD (domD₂_isDomination h)
  intro heq
  rcases hn with ⟨h₁, h₀⟩ | ⟨h₁, h₀⟩
  · have hn₁ : n ∈ part G γ₂ := heq ▸ mem_part hG.toIsCorrect hπ h₁
    exact incompatible_iff.2 ⟨(γ₂, n), true, Finset.mem_singleton_self _, h₀⟩
      (hG.toIsCorrect.compatible hn₁ hπ)
  · have hn₁ : n ∈ part G γ₁ := heq ▸ mem_part hG.toIsCorrect hπ h₁
    exact incompatible_iff.2 ⟨(γ₁, n), true, Finset.mem_singleton_self _, h₀⟩
      (hG.toIsCorrect.compatible hn₁ hπ)

/-- **Appendix 9, from the outside.** For the ontologist, `δ` is denumerable
(the whole situation is). Over any denumerable family of parts of the
conditions there is a generic part whose sets `γ(n)`, `γ ∈ δ`, are non-empty and
pairwise distinct: "there are at least `δ` sets of the type `γ(n)`" (p. 472). -/
theorem exists_generic_parts [Countable Γ] {𝓜 : Set (Set (TCond (Γ × ℕ)))}
    (h𝓜 : 𝓜.Countable) :
    ∃ G, IsGeneric 𝓜 G ∧ (∀ γ, (part G γ).Nonempty) ∧ Function.Injective (part G) := by
  let 𝓝 := 𝓜 ∪ range domD ∪ range fun γ : Γ × Γ => domD₂ γ.1 γ.2
  have h𝓝 : 𝓝.Countable := (h𝓜.union (countable_range _)).union (countable_range _)
  obtain ⟨G, hG, -⟩ := exists_generic h𝓝 ⊥
  refine ⟨G, hG.mono fun D hD => Or.inl (Or.inl hD),
    fun γ => part_nonempty hG γ (Or.inl (Or.inr ⟨γ, rfl⟩)), fun γ₁ γ₂ he => ?_⟩
  by_contra h
  exact part_ne hG h (Or.inr ⟨(γ₁, γ₂), rfl⟩) he

end TCond

/-! ### Appendix 10: the absenting of a cardinal -/

/-- The conditions of Section 5 (p. 424): finite sets of triplets `<n,α,x>`
(`n ∈ ω₀`, `α ∈ δ`), with the rule of Section 4 and "the supplementary rule":
"if a condition, for a fixed `n` and `α`, contains the triplet `<n,α,1>`, it
cannot contain the triplet `<n,β,1>` with `β` different from `α`". -/
@[ext] structure CCond (Γ : Type u) where
  /-- The triplets of the condition. -/
  trip : Finset ((ℕ × Γ) × Bool)
  /-- Never both `<n,α,0>` and `<n,α,1>`. -/
  rule : ∀ k, (k, false) ∈ trip → (k, true) ∉ trip
  /-- Never `<n,α,1>` and `<n,β,1>` with `α ≠ β`. -/
  rule₂ : ∀ n α β, ((n, α), true) ∈ trip → ((n, β), true) ∈ trip → α = β

namespace CCond

variable {Γ : Type u}

instance : PartialOrder (CCond Γ) where
  le p q := p.trip ⊆ q.trip
  le_refl p := Finset.Subset.refl p.trip
  le_trans _ _ _ h₁ h₂ := Finset.Subset.trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := CCond.ext (Finset.Subset.antisymm h₁ h₂)

/-- The empty condition. -/
instance : OrderBot (CCond Γ) where
  bot := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  bot_le p := Finset.empty_subset p.trip

/-- The condition `{<n,α,1>}`. -/
def single (n : ℕ) (α : Γ) : CCond Γ :=
  ⟨{((n, α), true)}, fun _ h₀ h₁ => by
    rw [Finset.mem_singleton] at h₀ h₁
    exact Bool.false_ne_true ((congrArg Prod.snd h₀).trans (congrArg Prod.snd h₁).symm),
   fun _ _ _ h₁ h₂ => by
    rw [Finset.mem_singleton] at h₁ h₂
    exact (Prod.mk.inj (Prod.mk.inj h₁).1).2.trans (Prod.mk.inj (Prod.mk.inj h₂).1).2.symm⟩

theorem single_le_iff {n : ℕ} {α : Γ} {p : CCond Γ} :
    single n α ≤ p ↔ ((n, α), true) ∈ p.trip :=
  Finset.singleton_subset_iff

/-- `f(n) = α` in `S(♀)`: "`[f(n) = α] ↔ {<n,α,1>} ∈ ♀`" (p. 473). -/
def fRel (G : Set (CCond Γ)) (n : ℕ) (α : Γ) : Prop := single n α ∈ G

/-- "The conditions `{<n,α,1>}` and `{<n,β,1>}` are incompatible if `α ≠ β`"
(p. 474). -/
theorem single_incompatible {n : ℕ} {α β : Γ} (h : α ≠ β) :
    ¬ Compatible (single n α) (single n β) := by
  rintro ⟨r, h₁, h₂⟩
  exact h (r.rule₂ n α β (h₁ (Finset.mem_singleton_self _)) (h₂ (Finset.mem_singleton_self _)))

/-- "It is definitely a function ... there cannot be two incompatible
conditions in ♀" (p. 474). -/
theorem fRel_functional {G : Set (CCond Γ)} (hG : IsCorrect G) {n : ℕ} {α β : Γ}
    (hα : fRel G n α) (hβ : fRel G n β) : α = β := by
  by_contra h
  exact single_incompatible h (hG.compatible hα hβ)

/-- The collapse has an antichain as large as `δ`, the conditions `{<0,α,1>}`
(as Appendix 11 requires of a forcing that absents `δ`). -/
theorem pairwiseIncompatible_singles :
    PairwiseIncompatible (range fun α : Γ => single 0 α) ∧
      Function.Injective fun α : Γ => single 0 α := by
  refine ⟨?_, fun α β he => ?_⟩
  · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
    exact single_incompatible fun h => hne (h ▸ rfl)
  · by_contra h
    have he' : single 0 α = single 0 β := he
    exact single_incompatible h (by rw [← he']; exact ⟨single 0 α, le_rfl, le_rfl⟩)

/-- "The family of conditions which contains at least one triplet of the type
`<n₁,α,1>` for a fixed `n₁`" (p. 473). -/
def domE (n : ℕ) : Set (CCond Γ) := {π | ∃ α, ((n, α), true) ∈ π.trip}

/-- ... "is a domination ... Simple exercise" (p. 473), `δ` being infinite. -/
theorem domE_isDomination [Infinite Γ] (n : ℕ) : IsDomination (domE n : Set (CCond Γ)) := by
  classical
  intro π hπ
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset (π.trip.image fun t => t.1.2)
  have hα' : ∀ m b, ((m, α), b) ∉ π.trip := fun m b h => hα (Finset.mem_image.2 ⟨_, h, rfl⟩)
  have hno : ∀ γ, ((n, γ), true) ∉ π.trip := fun γ h => hπ ⟨γ, h⟩
  refine ⟨⟨insert ((n, α), true) π.trip, ?_, ?_⟩, ⟨α, Finset.mem_insert_self _ _⟩,
    Finset.subset_insert _ _⟩
  · intro k h₀ h₁
    rw [Finset.mem_insert] at h₀ h₁
    rcases h₀ with h₀ | h₀
    · exact Bool.false_ne_true (congrArg Prod.snd h₀)
    rcases h₁ with h₁ | h₁
    · rw [(Prod.mk.inj h₁).1] at h₀
      exact hα' n false h₀
    · exact π.rule k h₀ h₁
  · intro m β β' h₁ h₂
    rw [Finset.mem_insert] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (Prod.mk.inj (Prod.mk.inj h₁).1).2.trans (Prod.mk.inj (Prod.mk.inj h₂).1).2.symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj h₁).1
      exact absurd h₂ (hno _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj h₂).1
      exact absurd h₁ (hno _)
    · exact π.rule₂ m β β' h₁ h₂

/-- "The family of conditions which contains at least one triplet of the type
`<n,α₁,1>` for a fixed `α₁`" (p. 473). -/
def domF (α : Γ) : Set (CCond Γ) := {π | ∃ n, ((n, α), true) ∈ π.trip}

/-- ... "is a domination ... Simple exercise" (p. 473). -/
theorem domF_isDomination (α : Γ) : IsDomination (domF α : Set (CCond Γ)) := by
  classical
  intro π _
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (π.trip.image fun t => t.1.1)
  have hn' : ∀ β b, ((n, β), b) ∉ π.trip := fun β b h => hn (Finset.mem_image.2 ⟨_, h, rfl⟩)
  refine ⟨⟨insert ((n, α), true) π.trip, ?_, ?_⟩, ⟨n, Finset.mem_insert_self _ _⟩,
    Finset.subset_insert _ _⟩
  · intro k h₀ h₁
    rw [Finset.mem_insert] at h₀ h₁
    rcases h₀ with h₀ | h₀
    · exact Bool.false_ne_true (congrArg Prod.snd h₀)
    rcases h₁ with h₁ | h₁
    · rw [(Prod.mk.inj h₁).1] at h₀
      exact hn' α false h₀
    · exact π.rule k h₀ h₁
  · intro m β β' h₁ h₂
    rw [Finset.mem_insert] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (Prod.mk.inj (Prod.mk.inj h₁).1).2.trans (Prod.mk.inj (Prod.mk.inj h₂).1).2.symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj h₁).1
      exact absurd h₂ (hn' _ _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj h₂).1
      exact absurd h₁ (hn' _ _)
    · exact π.rule₂ m β β' h₁ h₂

/-- "For every whole number `n₁ ∈ ω₀` there exists at least one `α ∈ δ` such
that `{<n₁,α,1>} ∈ ♀`" (p. 473). -/
theorem fRel_total [Infinite Γ] {𝓜 : Set (Set (CCond Γ))} {G : Set (CCond Γ)}
    (hG : IsGeneric 𝓜 G) (n : ℕ) (hE : domE n ∈ 𝓜) : ∃ α, fRel G n α := by
  obtain ⟨π, ⟨α, hα⟩, hπ⟩ := hG.meets _ hE (domE_isDomination n)
  exact ⟨α, hG.rd1 hπ (single_le_iff.2 hα)⟩

/-- "For every ordinal `α₁ ∈ δ` there exists at least one `n ∈ ω₀` such that
`{<n,α₁,1>} ∈ ♀`" (p. 473). -/
theorem fRel_onto {𝓜 : Set (Set (CCond Γ))} {G : Set (CCond Γ)} (hG : IsGeneric 𝓜 G)
    (α : Γ) (hF : domF α ∈ 𝓜) : ∃ n, fRel G n α := by
  obtain ⟨π, ⟨n, hn⟩, hπ⟩ := hG.meets _ hF (domF_isDomination α)
  exact ⟨n, hG.rd1 hπ (single_le_iff.2 hn)⟩

/-- **Appendix 10, from the outside.** A generic part (over any denumerable
family of parts) defines "a function of `ω₀` on `δ`, in the sense in which it
finds for every whole number `n` a corresponding element of `δ`, and every
element of `δ` is selected" (p. 474). -/
theorem exists_generic_onto [Countable Γ] [Infinite Γ] {𝓜 : Set (Set (CCond Γ))}
    (h𝓜 : 𝓜.Countable) :
    ∃ G, IsGeneric 𝓜 G ∧ ∃ f : ℕ → Γ, Function.Surjective f ∧ ∀ n α, fRel G n α ↔ f n = α := by
  let 𝓝 := 𝓜 ∪ range (domE : ℕ → Set (CCond Γ)) ∪ range (domF : Γ → Set (CCond Γ))
  have h𝓝 : 𝓝.Countable := (h𝓜.union (countable_range _)).union (countable_range _)
  obtain ⟨G, hG, -⟩ := exists_generic h𝓝 (⊥ : CCond Γ)
  choose f hf using fun n => fRel_total hG n (Or.inl (Or.inr ⟨n, rfl⟩))
  have key : ∀ n α, fRel G n α ↔ f n = α := fun n α =>
    ⟨fun h => fRel_functional hG.toIsCorrect (hf n) h, fun h => h ▸ hf n⟩
  refine ⟨G, hG.mono fun D hD => Or.inl (Or.inl hD), f, fun α => ?_, key⟩
  obtain ⟨n, hn⟩ := fRel_onto hG α (Or.inr ⟨α, rfl⟩)
  exact ⟨n, (key n α).1 hn⟩

/-- Badiou's "`π ≡ [f(β) = γ]`", read through the fundamental law of forcing:
in every generic extension whose generic part contains `π`, `f(β) = γ`. -/
def ForcesValue (𝓜 : Set (Set (CCond Γ))) (π : CCond Γ) (n : ℕ) (α : Γ) : Prop :=
  ∀ G, IsGeneric 𝓜 G → π ∈ G → fRel G n α

theorem single_forcesValue (𝓜 : Set (Set (CCond Γ))) (n : ℕ) (α : Γ) :
    ForcesValue 𝓜 (single n α) n α :=
  fun _ _ h => h

/-- **The gap in Appendix 11** (p. 476): "we have constructed in S ... sets of
conditions `©(βγ)` such that none of them are empty, and each of them solely
contains conditions which are incompatible with the conditions contained by
each of the others". Badiou has only shown incompatibility for one and the
same `β` (p. 475). In the collapse of Appendix 10, where `δ` *is* absented,
`©(0γ₁)` and `©(1γ₂)` contain compatible conditions, whatever `γ₁` and `γ₂`. -/
theorem appendix11_gap (𝓜 : Set (Set (CCond Γ))) (γ₁ γ₂ : Γ) :
    ∃ π₂ π₃, ForcesValue 𝓜 π₂ 0 γ₁ ∧ ForcesValue 𝓜 π₃ 1 γ₂ ∧ Compatible π₂ π₃ := by
  classical
  refine ⟨single 0 γ₁, single 1 γ₂, single_forcesValue _ _ _, single_forcesValue _ _ _,
    ⟨⟨{((0, γ₁), true), ((1, γ₂), true)}, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro k h₀ _
    simp at h₀
  · intro m β β' h₁ h₂
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | omega
  · exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  · exact Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

end CCond

/-! ### Appendix 11, corrected: the counting argument -/

/-- **The counting argument that Appendix 11 needs.** Suppose that for every
`γ ∈ δ` some set `C β γ` (Badiou's `©(βγ)`, `β ∈ α`) is non-empty ("for a
particular element `γ ∈ δ`, there exists `β ∈ α` such that `©(βγ)` is not
empty", p. 475), and that conditions of `C β γ₁` and `C β γ₂` are incompatible
when `γ₁ ≠ γ₂` (the incompatibility Badiou does prove). If every antichain has
at most `κ` elements, then `|δ| ≤ |α|·κ`. -/
theorem card_le_mul_of_cover {P α δ : Type u} [Preorder P] (C : α → δ → Set P)
    (hcover : ∀ γ, ∃ β, (C β γ).Nonempty)
    (hinc : ∀ β γ₁ γ₂, γ₁ ≠ γ₂ → ∀ p ∈ C β γ₁, ∀ q ∈ C β γ₂, ¬ Compatible p q)
    {κ : Cardinal.{u}} (hκ : ∀ A : Set P, PairwiseIncompatible A → Cardinal.mk A ≤ κ) :
    Cardinal.mk δ ≤ Cardinal.mk α * κ := by
  choose b c hc using hcover
  have hfib : ∀ β, Cardinal.mk {γ // b γ = β} ≤ κ := by
    intro β
    have hmem : ∀ γ : {γ // b γ = β}, c γ ∈ C β γ := by
      intro γ
      have h := hc γ
      rw [γ.property] at h
      exact h
    have hpair : PairwiseIncompatible (range fun γ : {γ // b γ = β} => c γ) := by
      rintro _ ⟨γ₁, rfl⟩ _ ⟨γ₂, rfl⟩ hne
      have hne' : (γ₁ : δ) ≠ γ₂ := fun h => hne (by rw [Subtype.ext h])
      exact hinc β _ _ hne' _ (hmem γ₁) _ (hmem γ₂)
    have hinj : Function.Injective fun γ : {γ // b γ = β} => c γ := by
      intro γ₁ γ₂ he
      by_contra hne
      have hne' : (γ₁ : δ) ≠ γ₂ := fun h => hne (Subtype.ext h)
      have he' : c γ₁ = c γ₂ := he
      exact hinc β _ _ hne' _ (hmem γ₁) _ (hmem γ₂)
        (by rw [he']; exact ⟨c γ₂, le_rfl, le_rfl⟩)
    rw [← Cardinal.mk_range_eq _ hinj]
    exact hκ _ hpair
  calc Cardinal.mk δ = Cardinal.mk (Σ β, {γ // b γ = β}) :=
        (Cardinal.mk_congr (Equiv.sigmaFiberEquiv b)).symm
    _ = Cardinal.sum fun β => Cardinal.mk {γ // b γ = β} := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum fun _ : α => κ := Cardinal.sum_le_sum _ _ hfib
    _ = Cardinal.mk α * κ := Cardinal.sum_const' _ _

/-- **Appendix 11, corrected.** If every antichain is denumerable, a cardinal
`δ` above `ω₀` cannot be covered in this way from a smaller `α`: a function of
`α` onto `δ` cannot be forced, and `δ` is maintained. With Appendix 12, this
applies to Cohen's conditions (`TCond.antichain_countable`). -/
theorem not_cover_of_countable_antichains {P α δ : Type u} [Preorder P] (C : α → δ → Set P)
    (hcover : ∀ γ, ∃ β, (C β γ).Nonempty)
    (hinc : ∀ β γ₁ γ₂, γ₁ ≠ γ₂ → ∀ p ∈ C β γ₁, ∀ q ∈ C β γ₂, ¬ Compatible p q)
    (hccc : ∀ A : Set P, PairwiseIncompatible A → A.Countable)
    (hδ : Cardinal.aleph0 < Cardinal.mk δ) (hα : Cardinal.mk α < Cardinal.mk δ) : False := by
  have h := card_le_mul_of_cover C hcover hinc (κ := Cardinal.aleph0)
    fun A hA => Cardinal.le_aleph0_iff_set_countable.2 (hccc A hA)
  exact absurd h (not_le.2 (Cardinal.mul_lt_of_lt hδ.le hα hδ))

end BeingAndEvent
