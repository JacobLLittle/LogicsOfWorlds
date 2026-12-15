/-
Being and Event, Meditations 13–15: infinity as the "second existential seal".

Badiou (p. 155–156): the void is "the only existential Idea which we have
retained up to this point"; infinity requires "an absolutely new axiomatic
decision ... there exists a limit ordinal", "our second existential assertion
after that of the name of the void".

We check the mathematical content: the hereditarily finite multiples contain
the void and are closed under every constructive Idea (pairing, union, power
set, separation, replacement), yet contain no limit ordinal. So the void
together with the constructive axioms cannot produce infinity: a second
existential decision is really needed.
-/
import BeingAndEvent.Nature
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset

namespace BeingAndEvent
open ZFSet

/-- Hereditarily finite multiples. -/
def HF (x : ZFSet) : Prop := Hereditarily (fun y => (y : Set ZFSet).Finite) x

theorem hf_iff {x : ZFSet} : HF x ↔ (x : Set ZFSet).Finite ∧ ∀ y ∈ x, HF y :=
  hereditarily_iff

theorem hf_void : HF ∅ :=
  hf_iff.2 ⟨by simp, fun y hy => (notMem_empty y hy).elim⟩

theorem hf_insert {x y : ZFSet} (hx : HF x) (hy : HF y) : HF (insert x y) := by
  rw [hf_iff] at hy ⊢
  refine ⟨by rw [coe_insert]; exact Set.Finite.insert x hy.1, fun z hz => ?_⟩
  rcases mem_insert_iff.1 hz with rfl | hz
  · exact hx
  · exact hy.2 z hz

theorem hf_singleton {x : ZFSet} (hx : HF x) : HF {x} := by
  rw [← LawfulSingleton.insert_empty_eq]; exact hf_insert hx hf_void

theorem hf_pair {x y : ZFSet} (hx : HF x) (hy : HF y) : HF {x, y} :=
  hf_insert hx (hf_singleton hy)

/-- Separation and every other way of taking a part: subsets of a
hereditarily finite multiple are hereditarily finite. -/
theorem hf_of_subset {x y : ZFSet} (hy : HF y) (h : x ⊆ y) : HF x := by
  rw [hf_iff] at hy ⊢
  exact ⟨Set.Finite.subset hy.1 (coe_subset_coe.2 h), fun z hz => hy.2 z (h hz)⟩

theorem hf_sep {x : ZFSet} (p : ZFSet → Prop) (hx : HF x) : HF (x.sep p) :=
  hf_of_subset hx sep_subset

theorem hf_sUnion {x : ZFSet} (hx : HF x) : HF (⋃₀ x) := by
  rw [hf_iff] at hx ⊢
  refine ⟨?_, fun z hz => ?_⟩
  · rw [coe_sUnion]
    exact Set.Finite.sUnion (Set.Finite.image _ hx.1)
      fun t ⟨y, hy, hyt⟩ => hyt ▸ (hf_iff.1 (hx.2 y hy)).1
  · obtain ⟨y, hy, hzy⟩ := mem_sUnion.1 hz
    exact (hf_iff.1 (hx.2 y hy)).2 z hzy

theorem hf_union {x y : ZFSet} (hx : HF x) (hy : HF y) : HF (x ∪ y) := by
  rw [hf_iff] at hx hy ⊢
  refine ⟨by rw [coe_union]; exact Set.Finite.union hx.1 hy.1, fun z hz => ?_⟩
  rcases mem_union.1 hz with hz | hz
  exacts [hx.2 z hz, hy.2 z hz]

theorem hf_powerset {x : ZFSet} (hx : HF x) : HF (powerset x) := by
  rw [hf_iff]
  refine ⟨?_, fun z hz => hf_of_subset hx (mem_powerset.1 hz)⟩
  have hfin : (x : Set ZFSet).Finite := (hf_iff.1 hx).1
  have : Finite (𝒫 (x : Set ZFSet)) := Set.Finite.to_subtype (Set.Finite.powerset hfin)
  exact Set.finite_coe_iff.1 (Finite.of_equiv _ (powersetEquiv x).symm)

/-- Replacement: a multiple whose elements are images, under any operation,
of the elements of a hereditarily finite multiple, with hereditarily finite
values, is hereditarily finite. -/
theorem hf_replacement {x y : ZFSet} (f : ZFSet → ZFSet) (hx : HF x)
    (hf : ∀ z ∈ x, HF (f z)) (hy : (y : Set ZFSet) ⊆ f '' (x : Set ZFSet)) : HF y := by
  rw [hf_iff]
  refine ⟨Set.Finite.subset (Set.Finite.image f (hf_iff.1 hx).1) hy, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hy hw
  exact hf z hz

/-- The finite von Neumann numerals: `0 = ∅`, `n + 1 = n ∪ {n}`. -/
def numeral : ℕ → ZFSet
  | 0 => ∅
  | n + 1 => insert (numeral n) (numeral n)

theorem numeral_mem_numeral {n m : ℕ} (h : n < m) : numeral n ∈ numeral m := by
  induction m with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact mem_insert_of_mem _ (ih h)
    · exact mem_insert _ _

theorem numeral_injective : Function.Injective numeral := by
  intro n m h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := numeral_mem_numeral hlt; rw [h] at this; exact mem_irrefl _ this
  · have := numeral_mem_numeral hlt; rw [h] at this; exact mem_irrefl _ this

/-- A limit natural multiple presents every finite numeral. -/
theorem Limit.numeral_mem {α : ZFSet} (h : Limit α) (n : ℕ) : numeral n ∈ α := by
  induction n with
  | zero => exact h.1.void_mem h.2.1
  | succ n ih => exact h.2.2 _ ih

/-- A limit ordinal is infinite. -/
theorem Limit.infinite {α : ZFSet} (h : Limit α) : (α : Set ZFSet).Infinite :=
  Set.infinite_of_injective_forall_mem numeral_injective h.numeral_mem

/-- **Infinity is a second decision.** No hereditarily finite multiple is a
limit ordinal, although the hereditarily finite multiples contain the void
and are closed under all the constructive Ideas above. -/
theorem not_hf_of_limit {α : ZFSet} (h : Limit α) : ¬ HF α :=
  fun hα => h.infinite (hf_iff.1 hα).1

end BeingAndEvent
