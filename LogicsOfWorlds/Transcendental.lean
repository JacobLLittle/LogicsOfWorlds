import Mathlib.Order.CompleteBooleanAlgebra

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

end LogicsOfWorlds
