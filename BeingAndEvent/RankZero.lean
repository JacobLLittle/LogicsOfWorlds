/-
Being and Event, Appendix 7 (Meditation 36): "Forcing of equality for names
of the nominal rank 0" (pp. 462–466).

A name of nominal rank 0 is made of pairs `⟨∅, π⟩`; it is determined by the set
`App(μ)` of conditions that appear in it, and its referent is `{∅}` if one of
those conditions is in the generic part and `∅` otherwise (Meditation 34).

Badiou defines, for such names (Badiou's order: `π₁ ⊂ π₂` means `π₂` dominates
`π₁`, written `π₁ ≤ π₂` here):

* `Inc(μ₁) = {π / (⟨∅,π₁⟩ ∈ μ₁) → π and π₁ are incompatible}` and
  `[π ≡ (μ₁ = ∅)] ↔ π ∈ Inc(μ₁)` (p. 463);
* `R` is a *reserve of domination* for `π₁` if `(∃π₂)[(π₂ ⊂ π₁) & π₂ ∈ R]`
  (p. 464);
* "To recapitulate" (p. 465):
  `π₃ ≡ (μ₁ ⊂ μ₂) ↔ π₃ ∈ Inc(μ₁) if Inc(μ₁) ≠ ∅`, and
  `π₃ ∈ {π / App(μ₁) and App(μ₂) are reserves of domination for π} if Inc(μ₁) = ∅`;
* `π₃` forces `μ₁ = μ₂` if it forces both inclusions (p. 465).

We check the direct proposition (soundness) and the converse. Findings:

1. The printed, case-split definition is sound, but its converse is false:
   when `Inc(μ)` is non-empty and the generic part contains a condition of `μ`,
   no condition of the generic part forces `μ ⊂ μ` (`printed_converse_fails`).
2. Badiou's own proof of the converse (p. 466) uses the reserve clause where
   the case split forbids it (`printed_proof_step_fails`). It is a proof for
   the disjunctive relation (`π ∈ Inc(μ₁)` *or* reserves), and for that
   relation the converse holds (`converse_sub`, `converse_eq`).
3. Even repaired, the relation is not Cohen's: the minimal condition does not
   force `μ = μ`, which is true in every extension (`bot_not_forces_self`).
   So Badiou's trichotomy "forced by ∅ / by a particular condition / not
   forceable" does not sort statements by their truth for this relation.
4. "Forced by π₁ ... erroneous in others (when ¬(π₁ ∈ ♀))" (p. 414) is false:
   a statement forced by `π₁` can hold in an extension whose generic part
   avoids `π₁` (`forced_true_without_forcing_condition`).
-/
import BeingAndEvent.Names
import BeingAndEvent.Series

universe u

namespace BeingAndEvent
open Set

section Defs

variable {P : Type u} [Preorder P]

/-- `Inc(μ)`: the conditions incompatible with every condition appearing in the
rank-0 name whose conditions are `A` (p. 462). -/
def Inc (A : Set P) : Set P := {π | ∀ π₁ ∈ A, ¬ Compatible π π₁}

/-- `R` is a *reserve of domination* for `π` (p. 464): some condition of `R`
is dominated by `π`. -/
def IsReserve (R : Set P) (π : P) : Prop := ∃ π₂ ∈ R, π₂ ≤ π

/-- Badiou's forcing of `μ₁ = ∅` for a rank-0 name (p. 463). -/
def ForcesEmpty (A : Set P) (π : P) : Prop := π ∈ Inc A

open Classical in
/-- Badiou's recapitulated forcing of `μ₁ ⊂ μ₂` for rank-0 names, exactly as
printed (p. 465): a case split on whether `Inc(μ₁)` is empty. -/
noncomputable def ForcesSubPrinted (A₁ A₂ : Set P) (π : P) : Prop :=
  if (Inc A₁).Nonempty then π ∈ Inc A₁ else IsReserve A₁ π ∧ IsReserve A₂ π

/-- The disjunctive relation that Badiou's proofs actually use. -/
def ForcesSub (A₁ A₂ : Set P) (π : P) : Prop :=
  π ∈ Inc A₁ ∨ (IsReserve A₁ π ∧ IsReserve A₂ π)

/-- Forcing of equality: forcing of both inclusions (p. 465), printed version. -/
def ForcesEqPrinted (A₁ A₂ : Set P) (π : P) : Prop :=
  ForcesSubPrinted A₁ A₂ π ∧ ForcesSubPrinted A₂ A₁ π

/-- Forcing of equality, disjunctive version. -/
def ForcesEq (A₁ A₂ : Set P) (π : P) : Prop := ForcesSub A₁ A₂ π ∧ ForcesSub A₂ A₁ π

theorem forcesSubPrinted_iff {A₁ A₂ : Set P} {π : P} :
    ForcesSubPrinted A₁ A₂ π ↔ π ∈ Inc A₁ ∨ (Inc A₁ = ∅ ∧ IsReserve A₁ π ∧ IsReserve A₂ π) := by
  unfold ForcesSubPrinted
  split_ifs with h
  · exact ⟨Or.inl, fun h' => h'.elim id fun ⟨he, _⟩ => absurd he h.ne_empty⟩
  · rw [not_nonempty_iff_eq_empty] at h
    simp [h]

/-- The printed relation implies the disjunctive one. -/
theorem ForcesSubPrinted.forcesSub {A₁ A₂ : Set P} {π : P} (h : ForcesSubPrinted A₁ A₂ π) :
    ForcesSub A₁ A₂ π :=
  (forcesSubPrinted_iff.1 h).imp id fun h => h.2

/-- `Inc(μ)` is closed upward: a condition dominating one incompatible with all
of `App(μ)` is itself incompatible with all of it. -/
theorem inc_mono {A : Set P} {π π' : P} (h : π ≤ π') (hπ : π ∈ Inc A) : π' ∈ Inc A :=
  fun π₁ h₁ ⟨r, hr, hr₁⟩ => hπ π₁ h₁ ⟨r, h.trans hr, hr₁⟩

theorem IsReserve.mono {R : Set P} {π π' : P} (h : π ≤ π') (hπ : IsReserve R π) :
    IsReserve R π' :=
  let ⟨π₂, h₂, h₂π⟩ := hπ; ⟨π₂, h₂, h₂π.trans h⟩

/-- The disjunctive relation is monotone: what a condition forces, every
condition dominating it forces. -/
theorem ForcesSub.mono {A₁ A₂ : Set P} {π π' : P} (h : π ≤ π') (hπ : ForcesSub A₁ A₂ π) :
    ForcesSub A₁ A₂ π' :=
  hπ.imp (inc_mono h) fun ⟨h₁, h₂⟩ => ⟨h₁.mono h, h₂.mono h⟩

theorem ForcesEq.mono {A₁ A₂ : Set P} {π π' : P} (h : π ≤ π') (hπ : ForcesEq A₁ A₂ π) :
    ForcesEq A₁ A₂ π' :=
  ⟨hπ.1.mono h, hπ.2.mono h⟩

end Defs

/-! ### Rank-0 names and their referents -/

namespace Name

variable {P : Type u}

/-- The empty name, whose referent is always `∅`. -/
def empty : Name P := mk PEmpty PEmpty.elim PEmpty.elim

/-- The name of nominal rank 0 made of the pairs `⟨∅, π⟩` for `π ∈ A`. -/
def rankZeroOf (A : Set P) : Name P := mk A (fun _ => empty) Subtype.val

theorem mem_ref_rankZeroOf {G : Set P} {A : Set P} {x : ZFSet.{u}} :
    x ∈ ref G (rankZeroOf A) ↔ (∃ π ∈ A, π ∈ G) ∧ x = ∅ := by
  have he : ref G (empty : Name P) = ∅ := ref_empty_name G
  simp only [rankZeroOf, mem_ref, he, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨π, hA, hG, rfl⟩
    exact ⟨⟨π, hA, hG⟩, rfl⟩
  · rintro ⟨⟨π, hA, hG⟩, rfl⟩
    exact ⟨π, hA, hG, rfl⟩

/-- The referent of a rank-0 name is empty exactly when none of its conditions
is in the generic part (p. 462). -/
theorem ref_rankZeroOf_eq_empty {G A : Set P} :
    ref G (rankZeroOf A) = ∅ ↔ ∀ π ∈ A, π ∉ G := by
  constructor
  · intro h π hA hG
    have : (∅ : ZFSet) ∈ ref G (rankZeroOf A) := mem_ref_rankZeroOf.2 ⟨⟨π, hA, hG⟩, rfl⟩
    rw [h] at this
    exact ZFSet.notMem_empty _ this
  · intro h
    ext x
    simp only [mem_ref_rankZeroOf, ZFSet.notMem_empty, iff_false, not_and]
    rintro ⟨π, hA, hG⟩
    exact absurd hG (h π hA)

theorem ref_rankZeroOf_subset {G A₁ A₂ : Set P} :
    ref G (rankZeroOf A₁) ⊆ ref G (rankZeroOf A₂) ↔
      ((∃ π ∈ A₁, π ∈ G) → ∃ π ∈ A₂, π ∈ G) := by
  constructor
  · intro h h₁
    exact (mem_ref_rankZeroOf.1 (h (mem_ref_rankZeroOf.2 ⟨h₁, rfl⟩))).1
  · intro h x hx
    obtain ⟨h₁, rfl⟩ := mem_ref_rankZeroOf.1 hx
    exact mem_ref_rankZeroOf.2 ⟨h h₁, rfl⟩

end Name

open Name

section Correct

variable {P : Type u} [Preorder P]

/-- **Direct proposition for `μ₁ = ∅`** (p. 463): a condition of `Inc(μ₁)` in a
correct part makes the referent empty. -/
theorem ref_eq_empty_of_forcesEmpty {G A : Set P} (hG : IsCorrect G) {π : P} (hπ : π ∈ G)
    (h : ForcesEmpty A π) : ref G (rankZeroOf A) = ∅ :=
  ref_rankZeroOf_eq_empty.2 fun π₁ h₁ h₁G => h π₁ h₁ (hG.compatible hπ h₁G)

/-- **Direct proposition for `μ₁ ⊂ μ₂`** (pp. 463–464), for the disjunctive
relation and hence also for the printed one. -/
theorem ref_subset_of_forcesSub {G A₁ A₂ : Set P} (hG : IsCorrect G) {π : P} (hπ : π ∈ G)
    (h : ForcesSub A₁ A₂ π) : ref G (rankZeroOf A₁) ⊆ ref G (rankZeroOf A₂) := by
  rcases h with h | ⟨-, π₂, h₂, h₂π⟩
  · rw [ref_eq_empty_of_forcesEmpty hG hπ h]
    exact ZFSet.empty_subset _
  · exact ref_rankZeroOf_subset.2 fun _ => ⟨π₂, h₂, hG.rd1 hπ h₂π⟩

theorem ref_eq_of_forcesEq {G A₁ A₂ : Set P} (hG : IsCorrect G) {π : P} (hπ : π ∈ G)
    (h : ForcesEq A₁ A₂ π) : ref G (rankZeroOf A₁) = ref G (rankZeroOf A₂) :=
  ZFSet.ext fun _ =>
    ⟨fun hz => ref_subset_of_forcesSub hG hπ h.1 hz, fun hz => ref_subset_of_forcesSub hG hπ h.2 hz⟩

end Correct

/-! ### The converse (pp. 465–466) -/

section Converse

variable {P : Type u} [Preorder P] [OrderBot P]

/-- Badiou's domination `D` (p. 465): the conditions that force `μ₁ = ∅` or
force `μ₁ = [{∅},∅]`, the latter being the rank-0 name `{⟨∅, ∅⟩}` of `{∅}`. -/
def badiouD (A : Set P) : Set P := {π | ForcesEmpty A π ∨ ForcesEq A {⊥} π}

/-- "The key point is that this set of conditions is a domination" (p. 466).
True for the disjunctive relation. -/
theorem badiouD_isDomination (A : Set P) : IsDomination (badiouD A) := by
  intro π₂ hπ₂
  by_cases h : π₂ ∈ Inc A
  · exact ⟨π₂, Or.inl h, le_rfl⟩
  · -- some `π₃` of `App(μ₁)` is compatible with `π₂`; a common dominant `π₄` forces
    -- `μ₁ = [{∅},∅]` because `App(μ₁)` and `{∅}` are reserves of domination for it
    simp only [Inc, mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨π₃, h₃, π₄, h₂₄, h₃₄⟩ := h
    have r₁ : IsReserve A π₄ := ⟨π₃, h₃, h₃₄⟩
    have r₂ : IsReserve ({⊥} : Set P) π₄ := ⟨⊥, rfl, bot_le⟩
    exact ⟨π₄, Or.inr ⟨Or.inr ⟨r₁, r₂⟩, Or.inr ⟨r₂, r₁⟩⟩, h₂₄⟩

/-- **Converse for `μ₁ = ∅`** (p. 466): if the referent is empty in a generic
extension, some condition of the generic part forces `μ₁ = ∅`. -/
theorem converse_empty {𝓜 : Set (Set P)} {G A : Set P} (hG : IsGeneric 𝓜 G)
    (hD : badiouD A ∈ 𝓜) (h : ref G (rankZeroOf A) = ∅) : ∃ π ∈ G, ForcesEmpty A π := by
  obtain ⟨π, hπD, hπG⟩ := hG.meets _ hD (badiouD_isDomination A)
  rcases hπD with hπ | hπ
  · exact ⟨π, hπG, hπ⟩
  · -- `π` would make the referent `{∅}`
    have hbot : (⊥ : P) ∈ G := hG.toIsCorrect.bot_mem ⟨π, hπG⟩
    have := ref_eq_of_forcesEq hG.toIsCorrect hπG hπ
    rw [h] at this
    have hne : (∅ : ZFSet) ∈ ref G (rankZeroOf ({⊥} : Set P)) :=
      mem_ref_rankZeroOf.2 ⟨⟨⊥, rfl, hbot⟩, rfl⟩
    rw [← this] at hne
    exact absurd hne (ZFSet.notMem_empty _)

/-- **Converse for `μ₁ ⊂ μ₂`**, for the disjunctive relation: if the referents
are included one in the other in a generic extension, a condition of the
generic part forces the inclusion. -/
theorem converse_sub {𝓜 : Set (Set P)} {G A₁ A₂ : Set P} (hG : IsGeneric 𝓜 G)
    (hD : badiouD A₁ ∈ 𝓜) (h : ref G (rankZeroOf A₁) ⊆ ref G (rankZeroOf A₂)) :
    ∃ π ∈ G, ForcesSub A₁ A₂ π := by
  by_cases h₁ : ∃ π ∈ A₁, π ∈ G
  · obtain ⟨π₁, hA₁, hG₁⟩ := h₁
    obtain ⟨π₂, hA₂, hG₂⟩ := ref_rankZeroOf_subset.1 h ⟨π₁, hA₁, hG₁⟩
    obtain ⟨π, hπ, h₁π, h₂π⟩ := hG.rd2 π₁ hG₁ π₂ hG₂
    exact ⟨π, hπ, Or.inr ⟨⟨π₁, hA₁, h₁π⟩, ⟨π₂, hA₂, h₂π⟩⟩⟩
  · push Not at h₁
    obtain ⟨π, hπ, hE⟩ := converse_empty hG hD (ref_rankZeroOf_eq_empty.2 h₁)
    exact ⟨π, hπ, Or.inl hE⟩

/-- **Converse for `μ₁ = μ₂`**, for the disjunctive relation. -/
theorem converse_eq {𝓜 : Set (Set P)} {G A₁ A₂ : Set P} (hG : IsGeneric 𝓜 G)
    (hD₁ : badiouD A₁ ∈ 𝓜) (hD₂ : badiouD A₂ ∈ 𝓜)
    (h : ref G (rankZeroOf A₁) = ref G (rankZeroOf A₂)) : ∃ π ∈ G, ForcesEq A₁ A₂ π := by
  obtain ⟨π₁, h₁G, h₁⟩ := converse_sub hG hD₁ fun _ hz => h ▸ hz
  obtain ⟨π₂, h₂G, h₂⟩ := converse_sub hG hD₂ fun _ hz => h ▸ hz
  obtain ⟨π, hπ, h₁π, h₂π⟩ := hG.rd2 π₁ h₁G π₂ h₂G
  exact ⟨π, hπ, h₁.mono h₁π, h₂.mono h₂π⟩

/-- **The fundamental equivalence holds for the disjunctive relation**: for
rank-0 names, the referents are equal in a generic extension iff some condition
of the generic part forces the equality. -/
theorem ref_eq_iff_exists_forcesEq {𝓜 : Set (Set P)} {G A₁ A₂ : Set P} (hG : IsGeneric 𝓜 G)
    (hD₁ : badiouD A₁ ∈ 𝓜) (hD₂ : badiouD A₂ ∈ 𝓜) :
    ref G (rankZeroOf A₁) = ref G (rankZeroOf A₂) ↔ ∃ π ∈ G, ForcesEq A₁ A₂ π :=
  ⟨converse_eq hG hD₁ hD₂, fun ⟨_, hπG, hπ⟩ => ref_eq_of_forcesEq hG.toIsCorrect hπG hπ⟩

omit [OrderBot P] in
/-- **The step of p. 466 fails for the printed definition.** When `Inc(μ₁)` is
non-empty, a condition dominating a condition of `App(μ₁)` (Badiou's `π₄`)
does not force `μ₁ ⊂ μ₂`, whatever `μ₂`; so it does not force
`μ₁ = [{∅},∅]`. -/
theorem printed_proof_step_fails {A₁ A₂ : Set P} (hInc : (Inc A₁).Nonempty) {π : P}
    (hπ : IsReserve A₁ π) : ¬ ForcesSubPrinted A₁ A₂ π := by
  rw [forcesSubPrinted_iff]
  rintro (h | ⟨he, -⟩)
  · obtain ⟨π₁, h₁, h₁π⟩ := hπ
    exact h π₁ h₁ ⟨π, le_rfl, h₁π⟩
  · exact hInc.ne_empty he

end Converse

/-! ### Counterexamples in Badiou's own conditions (finite 0/1 series) -/

namespace Series

/-- The series `<1>`. -/
def one : Series := ⟨[true]⟩

/-- The series `<0>`. -/
def zero : Series := ⟨[false]⟩

theorem one_zero_incompatible : ¬ Compatible one zero := by
  intro h
  exact snoc_incompatible ⊥ (by
    obtain ⟨r, h₁, h₂⟩ := h
    exact ⟨r, h₂, h₁⟩)

theorem zero_mem_inc_one : zero ∈ Inc ({one} : Set Series) := by
  rintro π₁ rfl h
  obtain ⟨r, h₁, h₂⟩ := h
  exact one_zero_incompatible ⟨r, h₂, h₁⟩

/-- **The converse fails for the printed definition** (pp. 465–466). Take the
rank-0 name `μ = {⟨∅, <1>⟩}`: `Inc(μ)` is non-empty (it contains `<0>`). For
every generic part through `<1>` (one exists over any denumerable situation),
`R(μ) ⊂ R(μ)` and `R(μ) = R(μ)` are veridical, but no condition of the generic
part forces `μ ⊂ μ` in the printed sense. -/
theorem printed_converse_fails {𝓜 : Set (Set Series)} (h𝓜 : 𝓜.Countable) :
    ∃ G, IsGeneric 𝓜 G ∧ ref G (rankZeroOf ({one} : Set Series)) ⊆ ref G (rankZeroOf {one}) ∧
      ∀ π ∈ G, ¬ ForcesSubPrinted ({one} : Set Series) {one} π := by
  obtain ⟨G, hG, hone⟩ := exists_generic h𝓜 one
  refine ⟨G, hG, fun _ hz => hz, fun π hπ h => ?_⟩
  rcases forcesSubPrinted_iff.1 h with h | ⟨he, -⟩
  · exact h one rfl (hG.toIsCorrect.compatible hπ hone)
  · rw [eq_empty_iff_forall_notMem] at he
    exact he zero zero_mem_inc_one

/-- **The minimal condition does not force `μ = μ`**, for the printed or the
repaired relation, although `R(μ) = R(μ)` holds in every extension. So the
three cases of p. 414 (forced by ∅ / by a particular condition / not
forceable) do not sort statements by their truth for this relation. -/
theorem bot_not_forces_self :
    ¬ ForcesEq ({one} : Set Series) {one} ⊥ ∧ ForcesEq ({one} : Set Series) {one} one := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases h.1 with h | ⟨⟨π₂, rfl, hle⟩, -⟩
    · exact h one rfl ⟨one, bot_le, le_rfl⟩
    · exact absurd (List.IsPrefix.length_le hle) (by decide)
  · have r : IsReserve ({one} : Set Series) one := ⟨one, rfl, le_rfl⟩
    exact ⟨Or.inr ⟨r, r⟩, Or.inr ⟨r, r⟩⟩

/-- **"Forced by π₁ ... erroneous when ¬(π₁ ∈ ♀)" is false** (p. 414; same
claim for every formula on p. 416). With `μ₁ = {⟨∅,<1>⟩, ⟨∅,<0>⟩}` and
`μ₂ = [{∅},∅]`, the condition `<1>` forces `μ₁ = μ₂` (in the printed sense, and
so in the repaired one), and in every generic extension through `<0>` the
equality is veridical although `<1>` is not in the generic part. -/
theorem forced_true_without_forcing_condition {𝓜 : Set (Set Series)} (h𝓜 : 𝓜.Countable) :
    ForcesEqPrinted ({one, zero} : Set Series) {⊥} one ∧
      ∃ G, IsGeneric 𝓜 G ∧ one ∉ G ∧
        ref G (rankZeroOf ({one, zero} : Set Series)) = ref G (rankZeroOf {⊥}) := by
  have hInc : Inc ({one, zero} : Set Series) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun π hπ => ?_
    have h1 := hπ one (Or.inl rfl)
    have h0 := hπ zero (Or.inr rfl)
    rw [compatible_iff] at h1 h0
    obtain ⟨l⟩ := π
    rcases l with _ | ⟨b, l⟩
    · exact h1 (Or.inl List.nil_prefix)
    · cases b
      · exact h0 (Or.inr ⟨l, rfl⟩)
      · exact h1 (Or.inr ⟨l, rfl⟩)
  have hInc' : Inc ({⊥} : Set Series) = ∅ := by
    ext π
    simp only [Inc, mem_singleton_iff, forall_eq, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_not]
    exact ⟨π, le_rfl, bot_le⟩
  have r₁ : IsReserve ({one, zero} : Set Series) one := ⟨one, Or.inl rfl, le_rfl⟩
  have r₂ : IsReserve ({⊥} : Set Series) one := ⟨⊥, rfl, bot_le⟩
  refine ⟨⟨forcesSubPrinted_iff.2 (Or.inr ⟨hInc, r₁, r₂⟩),
    forcesSubPrinted_iff.2 (Or.inr ⟨hInc', r₂, r₁⟩)⟩, ?_⟩
  obtain ⟨G, hG, hzero⟩ := exists_generic h𝓜 zero
  refine ⟨G, hG, fun hone => one_zero_incompatible (hG.toIsCorrect.compatible hone hzero), ?_⟩
  have hbot : (⊥ : Series) ∈ G := hG.toIsCorrect.rd1 hzero bot_le
  ext x
  simp only [mem_ref_rankZeroOf]
  exact and_congr_left fun _ => ⟨fun _ => ⟨⊥, rfl, hbot⟩, fun _ => ⟨zero, Or.inr rfl, hzero⟩⟩

end Series

end BeingAndEvent
