import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Book IV, Section 3.1: Ontology of worlds, "inaccessible closure" (pp. 331–335)

Badiou asks which operations a world `m`, taken ontologically as a set, must
be closed under. He requires

* **transitivity**: `A ∈ m` and `a ∈ A` imply `a ∈ m` (p. 332);
* **dissemination**: `A ∈ m` implies `⋃A ∈ m` (p. 332);
* **totalization**: `A ∈ m` implies `P(A) ∈ m` (p. 333).

From these he argues (p. 333–334) that every element of a world is strictly
smaller than the world, that every world is infinite, and that "the magnitude
of any world whatever is only measurable by an inaccessible infinite
cardinal".

The first two claims are correct and proved below. The third is **false** for
the standard notion of inaccessible cardinal: `V_(ω+ω)` satisfies all three
closure conditions, but its cardinality `ℶ_ω` is singular, hence not
inaccessible. What Badiou's argument actually shows is closer to "strong
limit" than to "inaccessible"; regularity would need a further closure
condition such as replacement, which he does not impose.

**AUDIT NOTE** (`paper/notes/audit.md`, §2.1). Badiou defines "inaccessible"
himself (dictionary, p. 581) as "cannot be obtained, on the basis of a smaller
cardinal", by union or power set, and counts `ℵ₀` as inaccessible. That is
an infinite strong limit cardinal, and `V_(ω+ω)` *does* meet it
(`Audit.omega_omega_badiouInaccessible`). The counterexample below refutes
only the standard reading. The claim fails on Badiou's own reading too, with
a different world: `Inaccessible.statement40_false`.
-/

namespace LogicsOfWorlds

open ZFSet Cardinal Ordinal Order

/-- A set closed under Badiou's three conditions (pp. 332–333). -/
structure IsClosedWorld (m : ZFSet.{u}) : Prop where
  transitive : m.IsTransitive
  sUnion_mem : ∀ A ∈ m, ⋃₀ A ∈ m
  powerset_mem : ∀ A ∈ m, powerset A ∈ m

namespace IsClosedWorld

variable {m : ZFSet.{u}} (hm : IsClosedWorld m)
include hm

/-- p. 333: no element of a world has the cardinality of the world. In fact
every element is strictly smaller. -/
theorem card_lt_of_mem {A : ZFSet.{u}} (hA : A ∈ m) : card A < card m := by
  have hsub : powerset A ⊆ m := hm.transitive.subset_of_mem (hm.powerset_mem A hA)
  calc card A < 2 ^ card A := cantor _
    _ = card (powerset A) := (card_powerset A).symm
    _ ≤ card m := card_mono hsub

/-- The power of an element is still below the world. -/
theorem two_pow_card_lt {A : ZFSet.{u}} (hA : A ∈ m) : 2 ^ card A < card m := by
  rw [← card_powerset]
  exact hm.card_lt_of_mem (hm.powerset_mem A hA)

/-- p. 334: a nonempty world is infinite. -/
theorem aleph0_le_card {A : ZFSet.{u}} (hA : A ∈ m) : ℵ₀ ≤ card m := by
  have hmem : ∀ n : ℕ, (powerset^[n] A) ∈ m := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hm.powerset_mem _ ih
  have hcard : ∀ n : ℕ, (n : Cardinal) ≤ card (powerset^[n] A) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', card_powerset]
      calc ((n + 1 : ℕ) : Cardinal) ≤ ((2 ^ n : ℕ) : Cardinal) :=
            Nat.cast_le.mpr (Nat.lt_two_pow_self)
        _ = 2 ^ (n : Cardinal) := by push_cast; rfl
        _ ≤ 2 ^ card (powerset^[n] A) := power_le_power_left two_ne_zero ih
  rw [aleph0_le]
  exact fun n => (hcard n).trans (hm.card_lt_of_mem (hmem n)).le

end IsClosedWorld

/-- Every `V_o` at a limit ordinal `o` is a closed world. -/
theorem vonNeumann_isClosedWorld {o : Ordinal.{u}} (ho : IsSuccLimit o) :
    IsClosedWorld (V_ o) where
  transitive := isTransitive_vonNeumann o
  sUnion_mem A hA := by
    rw [mem_vonNeumann] at *
    exact (rank_sUnion_le A).trans_lt hA
  powerset_mem A hA := by
    rw [mem_vonNeumann] at *
    rw [rank_powerset]
    exact ho.succ_lt hA

/-- **Counterexample to "inaccessible closure"** (p. 334): `V_(ω+ω)` is a
closed world whose cardinality is not inaccessible. -/
theorem not_inaccessible_vonNeumann :
    IsClosedWorld (V_ (ω + ω : Ordinal.{u})) ∧
      ¬ IsInaccessible (card (V_ (ω + ω : Ordinal.{u}))) := by
  refine ⟨vonNeumann_isClosedWorld ?_, ?_⟩
  · exact isSuccLimit_add _ isSuccLimit_omega0
  · intro h
    have h1 := h.preBeth_ord
    rw [card_vonNeumann] at h1
    have h2 : (preBeth (ω + ω : Ordinal.{u})).ord = ω + ω := preBeth_inj.mp h1
    have h3 : preBeth (ω + ω : Ordinal.{u}) = ℵ₀ := by
      have := congrArg Ordinal.card h2
      rwa [card_ord, card_add, card_omega0, aleph0_add_aleph0] at this
    have h4 : preBeth (ω : Ordinal.{u}) < preBeth (ω + ω) :=
      preBeth_lt_preBeth.mpr (lt_add_of_pos_right _ omega0_pos)
    rw [preBeth_omega, h3] at h4
    exact lt_irrefl _ h4

end LogicsOfWorlds
