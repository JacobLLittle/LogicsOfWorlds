import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Tactic.TFAE

/-!
# Book II, Section 3: Algebra of the Transcendental (LoW pp. 153–171)

Badiou's transcendental `T` of a world is a partially ordered set with

* a minimum `µ` (§4, p. 159–160),
* binary conjunction `p ∩ q`, the greatest lower bound (§5, p. 160–163),
* an envelope `Σ B` for *every* subset `B`, the least upper bound (§6, p. 163–165),
* distributivity of `∩` over `Σ`: `p ∩ Σ B = Σ {p ∩ b | b ∈ B}` (§7, p. 165–166).

This is exactly a *frame* (complete Heyting algebra), Mathlib's `Order.Frame`.
So throughout we write `[Order.Frame T]` and use Mathlib notation:

| Badiou        | Lean            |
|---------------|-----------------|
| `µ`           | `⊥`             |
| `M`           | `⊤`             |
| `p ∩ q`       | `p ⊓ q`         |
| `Σ B`         | `sSup B`, `⨆ b ∈ B, f b` |
| `p ⇒ q`       | `p ⇨ q`         |
| `¬p` (reverse)| `pᶜ`            |

This file records the small propositions of Book II §3 as checks that the
translation is faithful. They are all immediate from Mathlib.
-/

namespace LogicsOfWorlds

variable {T : Type*} [Order.Frame T]

/-- **P.0** (p. 162): `p ≤ q ↔ p ∩ q = p`. -/
theorem P0 (p q : T) : p ≤ q ↔ p ⊓ q = p := inf_eq_left.symm

/-- Uniqueness of the minimum (p. 160) is antisymmetry: any two minima agree. -/
theorem minimum_unique (m m' : T) (hm : ∀ p, m ≤ p) (hm' : ∀ p, m' ≤ p) : m = m' :=
  le_antisymm (hm m') (hm' m)

/-- Conjunction with the minimum is the minimum (p. 163). -/
theorem inf_mu (p : T) : p ⊓ ⊥ = ⊥ := inf_bot_eq p

/-- Distributivity of `∩` over `Σ` (§7, p. 165), Badiou's third axiom. -/
theorem inf_envelope (p : T) (B : Set T) : p ⊓ sSup B = ⨆ b ∈ B, p ⊓ b :=
  inf_sSup_eq

/-- §10 (p. 169): the reverse of the minimum is a maximum. -/
theorem reverse_mu_max : (⊥ : T)ᶜ = ⊤ := compl_bot

/-! ## Reverse and dependence (Book II §3.9–3.11, pp. 167–172)

Badiou defines both operations as envelopes. We take his definitions
literally and prove they agree with Mathlib's Heyting operations. -/

/-- **Reverse** `¬p := Σ{q | p ∩ q = µ}` (p. 167). -/
def reverse (p : T) : T := sSup {q | p ⊓ q = ⊥}

/-- **Dependence** `p ⇒ q := Σ{t | p ∩ t ≤ q}` (p. 171). -/
def dependence (p q : T) : T := sSup {t | p ⊓ t ≤ q}

theorem dependence_eq_himp (p q : T) : dependence p q = p ⇨ q := by
  apply le_antisymm
  · exact sSup_le fun t ht => le_himp_iff.mpr (by rw [inf_comm]; exact ht)
  · exact le_sSup (show p ⊓ (p ⇨ q) ≤ q by rw [inf_comm]; exact himp_inf_le)

theorem reverse_eq_compl (p : T) : reverse p = pᶜ := by
  rw [← himp_bot, ← dependence_eq_himp]
  simp only [reverse, dependence, le_bot_iff]

/-- (a) `p ∩ ¬p = µ` (p. 168). -/
theorem inf_reverse (p : T) : p ⊓ reverse p = ⊥ := by
  rw [reverse_eq_compl]; exact inf_compl_eq_bot

/-- (b) `p ≤ ¬¬p` (p. 168). -/
theorem le_reverse_reverse (p : T) : p ≤ reverse (reverse p) := by
  rw [reverse_eq_compl, reverse_eq_compl]; exact le_compl_compl

/-- `¬¬µ = µ` and `¬¬M = M` (p. 170). -/
theorem reverse_reverse_bot : reverse (reverse (⊥ : T)) = ⊥ := by
  simp [reverse_eq_compl]
theorem reverse_reverse_top : reverse (reverse (⊤ : T)) = ⊤ := by
  simp [reverse_eq_compl]

/-- `p ⇒ q = M ↔ p ≤ q` (p. 171–172). -/
theorem dependence_eq_top_iff (p q : T) : dependence p q = ⊤ ↔ p ≤ q := by
  rw [dependence_eq_himp, himp_eq_top_iff]

/-! ## Classical worlds (Book II §5 and Appendix, pp. 183–190)

Badiou calls a transcendental *Boolean* when it satisfies one, hence all,
of: double negation, excluded middle, and "`¬p = µ` has only the solution
`M`". The equivalence holds, but only as a statement about *all* `p` at
once: step 3 of his proof (p. 190) uses the third property for the degree
`p ∪ ¬p`, not for `p`. Pointwise, double negation does not imply excluded
middle (e.g. a regular open set in a topology). -/

theorem classical_tfae :
    List.TFAE [∀ p : T, reverse (reverse p) = p,
               ∀ p : T, p ⊔ reverse p = ⊤,
               ∀ p : T, reverse p = ⊥ → p = ⊤] := by
  simp only [reverse_eq_compl]
  tfae_have 2 → 1 := fun h p => by
    apply le_antisymm _ le_compl_compl
    -- ¬¬p = ¬¬p ∩ (¬p ∪ p) = (¬¬p ∩ ¬p) ∪ (¬¬p ∩ p) = ¬¬p ∩ p
    calc pᶜᶜ = pᶜᶜ ⊓ (p ⊔ pᶜ) := by rw [h p, inf_top_eq]
      _ = (pᶜᶜ ⊓ p) ⊔ (pᶜᶜ ⊓ pᶜ) := inf_sup_left _ _ _
      _ = pᶜᶜ ⊓ p := by rw [inf_comm pᶜᶜ pᶜ, inf_compl_eq_bot, sup_bot_eq]
      _ ≤ p := inf_le_right
  tfae_have 1 → 3 := fun h p hp => by
    rw [← h p, hp, compl_bot]
  tfae_have 3 → 2 := fun h p => by
    apply h
    -- ¬(p ∪ ¬p) = ¬p ∩ ¬¬p = µ, in every frame
    rw [compl_sup, inf_compl_eq_bot]
  tfae_finish

end LogicsOfWorlds
