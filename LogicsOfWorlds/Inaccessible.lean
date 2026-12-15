import LogicsOfWorlds.Audit

/-!
# Statement 40 fails on Badiou's own definition of "inaccessible"

Statement 40 (p. 575): "Ontologically, the dimension of any world …
is that of an inaccessible cardinal." Badiou defines "inaccessible" in the
dictionary (p. 581): cardinals "that cannot be obtained, on the basis of a
smaller cardinal", by union or power set, so that `ℵ₀` counts. That is an
infinite strong limit (`Audit.IsBadiouInaccessible`). His world is an
"ontologically closed" set: transitive and closed under dissemination `⋃`
and totalization `P` (pp. 332–333; dictionary p. 582), `IsClosedWorld`.

`Audit.lean` shows that the earlier counterexample `V_(ω+ω)` *is*
Badiou-inaccessible. This file shows that the claim nevertheless fails:

* `H` is the set of all `z` of rank below `ω·3` all of whose iterated unions
  `⋃^k z` have fewer than `ℶ_ω` elements. It is a closed world (`H_closed`),
  and every element of it has fewer than `ℶ_ω` elements
  (`card_lt_of_mem_H`).
* `|H| ≤ 2^ℶ_ω`, by induction on rank: each element of rank `< β + 1` is a
  subset of fewer than `ℶ_ω` elements of rank `< β` (`card_H_le`).
* `|H| > ℶ_ω`, by König's theorem: for every choice of subsets
  `u_n ⊆ V_(ω+n)`, the set `{w₀, w₁, …}`, where `w_n` buries `u_n` under `n`
  singletons, is in `H`. Its `k`-fold unions only reach the `u_n` with
  `n ≤ k`, so they stay below `ℶ_ω`. There are `∏ₙ 2^ℶₙ > Σₙ ℶₙ ≥ ℶ_ω` such
  sets (`κ_lt_card_H`).

Hence `ℶ_ω < |H| ≤ 2^ℶ_ω`: the smaller cardinal `ℶ_ω` reaches `|H|` by one
totalization, and `|H|` is not inaccessible even in Badiou's weak sense
(`statement40_false`). Badiou's proof (pp. 333–334) shows only that no
*element* of a world, nor its union or power set, reaches the world's
cardinality (`Audit.closedWorld_element_bounds`). The step from "no element"
to "no smaller cardinal" is the gap: a world can be strictly larger than all
of its beings by more than one power-set step.
-/

namespace LogicsOfWorlds

namespace Inaccessible

open ZFSet Cardinal Ordinal Order

/-- `k`-fold union. -/
def U (k : ℕ) (z : ZFSet.{0}) : ZFSet.{0} := (fun s : ZFSet.{0} => ⋃₀ s)^[k] z

theorem U_zero (z : ZFSet.{0}) : U 0 z = z := rfl

theorem U_succ (k : ℕ) (z : ZFSet.{0}) : U (k + 1) z = U k (⋃₀ z) :=
  Function.iterate_succ_apply _ _ _

theorem U_succ' (k : ℕ) (z : ZFSet.{0}) : U (k + 1) z = ⋃₀ (U k z) :=
  Function.iterate_succ_apply' _ _ _

theorem U_add (j k : ℕ) (z : ZFSet.{0}) : U (j + k) z = U j (U k z) :=
  Function.iterate_add_apply _ _ _ _

theorem sUnion_mono {x y : ZFSet.{0}} (h : x ⊆ y) : ⋃₀ x ⊆ ⋃₀ y := fun z hz => by
  rw [mem_sUnion] at hz ⊢
  obtain ⟨t, ht, hzt⟩ := hz
  exact ⟨t, h ht, hzt⟩

theorem U_mono (k : ℕ) {x y : ZFSet.{0}} (h : x ⊆ y) : U k x ⊆ U k y := by
  induction k with
  | zero => exact h
  | succ k ih => rw [U_succ', U_succ']; exact sUnion_mono ih

theorem subset_sUnion_of_mem' {x y : ZFSet.{0}} (h : y ∈ x) : y ⊆ ⋃₀ x := fun z hz =>
  mem_sUnion.mpr ⟨y, h, hz⟩

/-- An element of `⋃^k z` has all its iterated unions inside those of `z`. -/
theorem U_of_mem {k : ℕ} {z y : ZFSet.{0}} (hy : y ∈ U k z) (j : ℕ) :
    U j y ⊆ U (j + (k + 1)) z := by
  rw [U_add, U_succ']
  exact U_mono j (subset_sUnion_of_mem' hy)

theorem sUnion_powerset' (z : ZFSet.{0}) : ⋃₀ (powerset z) = z := by
  ext y
  rw [mem_sUnion]
  constructor
  · rintro ⟨t, ht, hyt⟩
    exact mem_powerset.mp ht hyt
  · intro hy
    exact ⟨z, mem_powerset.mpr fun _ h => h, hy⟩

/-- `κ = ℶ_ω`, the cardinality of `V_(ω+ω)`. -/
noncomputable abbrev κ : Cardinal.{0} := preBeth (ω + ω)

theorem κ_strongLimit : IsStrongLimit κ :=
  isStrongLimit_preBeth.mpr (isSuccLimit_add _ isSuccLimit_omega0)

/-- A set is **good** if all its iterated unions are smaller than `ℶ_ω`. -/
def Good (z : ZFSet.{0}) : Prop := ∀ k, card (U k z) < κ

theorem Good.mem {z y : ZFSet.{0}} (hz : Good z) (hy : y ∈ z) : Good y := fun j =>
  (card_mono (U_of_mem (k := 0) hy j)).trans_lt (hz _)

theorem Good.sUnion {z : ZFSet.{0}} (hz : Good z) : Good (⋃₀ z) := fun j => by
  rw [← U_succ]; exact hz _

theorem Good.powerset {z : ZFSet.{0}} (hz : Good z) : Good (powerset z) := by
  intro j
  cases j with
  | zero =>
    rw [U_zero, card_powerset]
    exact κ_strongLimit.isStrongPrelimit (hz 0)
  | succ j =>
    rw [U_succ, sUnion_powerset']
    exact hz j

/-- The height of the world: `ω·3`. -/
noncomputable abbrev α : Ordinal.{0} := ω + ω + ω

theorem α_limit : IsSuccLimit α := isSuccLimit_add _ isSuccLimit_omega0

/-- **The world `H`**: the good sets of rank below `ω·3`. -/
noncomputable def H : ZFSet.{0} := (V_ α).sep Good

theorem mem_H {z : ZFSet.{0}} : z ∈ H ↔ z ∈ V_ α ∧ Good z := mem_sep

/-- `H` is closed under Badiou's three conditions. -/
theorem H_closed : IsClosedWorld H where
  transitive := fun z hz y hy => by
    rw [mem_H] at hz ⊢
    exact ⟨isTransitive_vonNeumann α z hz.1 hy, hz.2.mem hy⟩
  sUnion_mem A hA := by
    rw [mem_H] at hA ⊢
    exact ⟨(vonNeumann_isClosedWorld α_limit).sUnion_mem A hA.1, hA.2.sUnion⟩
  powerset_mem A hA := by
    rw [mem_H] at hA ⊢
    exact ⟨(vonNeumann_isClosedWorld α_limit).powerset_mem A hA.1, hA.2.powerset⟩

/-- Every element of `H` is smaller than `ℶ_ω`. -/
theorem card_lt_of_mem_H {z : ZFSet.{0}} (hz : z ∈ H) : card z < κ :=
  (mem_H.mp hz).2 0

/-! ## Upper bound: `|H| ≤ 2^ℶ_ω`, by induction on rank -/

theorem aleph0_le_κ : ℵ₀ ≤ κ := by
  rw [← preBeth_omega]; exact preBeth_mono (by simp)

/-- The elements of `H` of rank below `ω + ω + n`. -/
noncomputable def A (n : ℕ) : ZFSet.{0} := H.sep (· ∈ V_ (ω + ω + (n : Ordinal)))

theorem mem_A {n : ℕ} {z : ZFSet.{0}} : z ∈ A n ↔ z ∈ H ∧ z ∈ V_ (ω + ω + (n : Ordinal)) :=
  mem_sep

theorem card_A_zero : card (A 0) ≤ 2 ^ κ := by
  have : A 0 ⊆ V_ (ω + ω) := fun z hz => by
    have := (mem_A.mp hz).2
    simpa using this
  calc card (A 0) ≤ card (V_ (ω + ω)) := card_mono this
    _ = κ := card_vonNeumann _
    _ ≤ 2 ^ κ := (cantor κ).le

theorem two_pow_κ_pow : ((2 : Cardinal.{0}) ^ κ) ^ κ = 2 ^ κ := by
  rw [← power_mul, mul_eq_self aleph0_le_κ]

theorem card_A_succ (n : ℕ) (ih : card (A n) ≤ 2 ^ κ) : card (A (n + 1)) ≤ 2 ^ κ := by
  -- each element of `A (n+1)` is a small subset of `A n`
  let g : A (n + 1) → {t : Set (A n) // #t ≤ lift.{1} κ} := fun z =>
    ⟨{y | y.1 ∈ z.1}, by
      have hz : z.1 ∈ H := (mem_A.mp z.2).1
      calc #({y | y.1 ∈ z.1} : Set (A n)) ≤ #(z.1 : Type 1) :=
            mk_le_of_injective (f := fun y : ({y | y.1 ∈ z.1} : Set (A n)) =>
              (⟨y.1.1, y.2⟩ : (z.1 : Type 1)))
              fun a b h => by
                simp only [Subtype.mk.injEq] at h
                exact Subtype.ext (Subtype.ext h)
        _ = lift.{1} (card z.1) := cardinalMk_coe_sort
        _ ≤ lift.{1} κ := Cardinal.lift_le.mpr (card_lt_of_mem_H hz).le⟩
  have hg : Function.Injective g := by
    intro z z' h
    have hset : ({y | y.1 ∈ z.1} : Set (A n)) = {y | y.1 ∈ z'.1} := congrArg Subtype.val h
    -- members of an element of `A (n+1)` lie in `A n`
    have sub : ∀ w : A (n + 1), ∀ v, v ∈ w.1 → v ∈ A n := fun w v hv => by
      obtain ⟨hwH, hwV⟩ := mem_A.mp w.2
      refine mem_A.mpr ⟨H_closed.transitive _ hwH hv, ?_⟩
      rw [mem_vonNeumann] at hwV ⊢
      have h1 := rank_lt_of_mem hv
      rw [Nat.cast_succ, ← add_assoc] at hwV
      exact lt_of_lt_of_le h1 (Order.lt_add_one_iff.mp hwV)
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      have : (⟨v, sub z v hv⟩ : A n) ∈ ({y | y.1 ∈ z'.1} : Set (A n)) := hset ▸ hv
      exact this
    · intro hv
      have : (⟨v, sub z' v hv⟩ : A n) ∈ ({y | y.1 ∈ z.1} : Set (A n)) := hset.symm ▸ hv
      exact this
  have h1 : lift.{1} (card (A (n + 1))) ≤ lift.{1} (2 ^ κ) := by
    rw [← cardinalMk_coe_sort]
    calc #(A (n + 1) : Type 1) ≤ #{t : Set (A n) // #t ≤ lift.{1} κ} := mk_le_of_injective hg
      _ ≤ max #(A n : Type 1) ℵ₀ ^ lift.{1} κ := mk_bounded_set_le _ _
      _ ≤ lift.{1} (2 ^ κ) ^ lift.{1} κ := by
          apply power_le_power_right
          rw [cardinalMk_coe_sort]
          refine max_le (Cardinal.lift_le.mpr ih) ?_
          rw [← lift_aleph0.{1, 0}, Cardinal.lift_le]
          exact aleph0_le_κ.trans (cantor κ).le
      _ = lift.{1} (2 ^ κ) := by rw [← lift_power, two_pow_κ_pow]
  exact Cardinal.lift_le.mp h1

theorem card_A (n : ℕ) : card (A n) ≤ 2 ^ κ := by
  induction n with
  | zero => exact card_A_zero
  | succ n ih => exact card_A_succ n ih

theorem lt_add_nat {a b : Ordinal.{0}} (h : a < b + ω) : ∃ n : ℕ, a < b + n := by
  by_cases hab : a < b
  · exact ⟨0, by simpa using hab⟩
  · push Not at hab
    have hc : a - b < ω := by
      rw [← Ordinal.add_sub_cancel_of_le hab] at h
      exact (add_lt_add_iff_left b).mp h
    rw [← Ordinal.add_sub_cancel_of_le hab]
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hc
    rw [hn]
    exact ⟨n + 1, by rw [Nat.cast_succ]; exact (add_lt_add_iff_left b).mpr (Order.lt_add_one_iff.mpr le_rfl)⟩

theorem H_subset : H ⊆ ⋃ n : ℕ, A n := fun z hz => by
  rw [mem_iUnion]
  have hzV := (mem_H.mp hz).1
  rw [mem_vonNeumann] at hzV
  obtain ⟨n, hn⟩ := lt_add_nat hzV
  exact ⟨n, mem_A.mpr ⟨hz, mem_vonNeumann.mpr hn⟩⟩

/-- **Upper bound**: `|H| ≤ 2^ℶ_ω`. -/
theorem card_H_le : card H ≤ 2 ^ κ := by
  have h := lift_card_iUnion_le_sum_card (f := A)
  simp only [Cardinal.lift_id] at h
  calc card H ≤ card (⋃ n : ℕ, A n) := card_mono H_subset
    _ ≤ sum fun n : ℕ => card (A n) := h
    _ ≤ sum fun _ : ℕ => (2 : Cardinal.{0}) ^ κ := sum_le_sum _ _ fun n => card_A n
    _ = ℵ₀ * 2 ^ κ := by rw [sum_const, mk_nat, lift_aleph0, Cardinal.lift_id]
    _ = 2 ^ κ := mul_eq_right (aleph0_le_κ.trans (cantor κ).le) (aleph0_le_κ.trans (cantor κ).le)
        aleph0_ne_zero

/-! ## Lower bound: `|H| > ℶ_ω`, by König's theorem -/

/-- `n`-fold singleton. -/
def S (n : ℕ) (t : ZFSet.{0}) : ZFSet.{0} := (fun s : ZFSet.{0} => ({s} : ZFSet.{0}))^[n] t

theorem S_succ (n : ℕ) (t : ZFSet.{0}) : S (n + 1) t = {S n t} :=
  Function.iterate_succ_apply' _ _ _

/-- Not a singleton. -/
def NS (a : ZFSet.{0}) : Prop := ∀ c, a ≠ {c}

theorem S_inj {a b : ZFSet.{0}} (ha : NS a) (hb : NS b) :
    ∀ {n m : ℕ}, S n a = S m b → n = m ∧ a = b
  | 0, 0, h => ⟨rfl, h⟩
  | 0, m + 1, h => absurd (by rw [S_succ] at h; exact h) (ha _)
  | n + 1, 0, h => absurd (by rw [S_succ] at h; exact h.symm) (hb _)
  | n + 1, m + 1, h => by
    rw [S_succ, S_succ, singleton_inj] at h
    obtain ⟨h1, h2⟩ := S_inj ha hb h
    exact ⟨by rw [h1], h2⟩

theorem U_S (j i : ℕ) (t : ZFSet.{0}) : U j (S (j + i) t) = S i t := by
  induction j with
  | zero => simp [U_zero]
  | succ j ih =>
    rw [U_succ, show j + 1 + i = (j + i) + 1 by omega, S_succ, sUnion_singleton, ih]

theorem U_S_self (n : ℕ) (t : ZFSet.{0}) : U n (S n t) = t := by
  have h := U_S n 0 t
  rw [Nat.add_zero] at h
  exact h

theorem sUnion_subset_V {x : ZFSet.{0}} {o : Ordinal.{0}} (h : x ⊆ V_ o) : ⋃₀ x ⊆ V_ o :=
  fun z hz => by
    obtain ⟨t, ht, hzt⟩ := mem_sUnion.mp hz
    exact isTransitive_vonNeumann o t (h ht) hzt

theorem U_subset_V {x : ZFSet.{0}} {o : Ordinal.{0}} (h : x ⊆ V_ o) (k : ℕ) : U k x ⊆ V_ o := by
  induction k with
  | zero => exact h
  | succ k ih => rw [U_succ']; exact sUnion_subset_V ih

/-- The base of the `n`-th coordinate. -/
noncomputable abbrev B (n : ℕ) : ZFSet.{0} := V_ (ω + (n : Ordinal))

theorem not_mem_V_self (o : Ordinal.{0}) : V_ o ∉ V_ o := fun h => by
  rw [mem_vonNeumann, rank_vonNeumann] at h; exact lt_irrefl _ h

theorem singleton_V_not_mem (o : Ordinal.{0}) : ({V_ o} : ZFSet.{0}) ∉ V_ o := fun h => by
  rw [mem_vonNeumann, rank_singleton, rank_vonNeumann] at h
  exact absurd h (not_lt.mpr (Order.le_succ o))

/-- Tag a subset of `B n` with two fixed elements outside it, so that it is
never a singleton. -/
noncomputable def tag (n : ℕ) (u : ZFSet.{0}) : ZFSet.{0} := insert (B n) (insert {B n} u)

theorem tag_NS (n : ℕ) (u : ZFSet.{0}) : NS (tag n u) := fun c h => by
  have h1 : B n ∈ tag n u := mem_insert _ _
  have h2 : ({B n} : ZFSet.{0}) ∈ tag n u := mem_insert_of_mem _ (mem_insert _ _)
  rw [h, mem_singleton] at h1 h2
  have h3 : ({B n} : ZFSet.{0}) = B n := h2.trans h1.symm
  have h4 : B n ∈ ({B n} : ZFSet.{0}) := mem_singleton.mpr rfl
  rw [h3] at h4
  exact not_mem_V_self _ h4

theorem tag_inj {n : ℕ} {u v : ZFSet.{0}} (hu : u ⊆ B n) (hv : v ⊆ B n)
    (h : tag n u = tag n v) : u = v := by
  have key : ∀ {u v : ZFSet.{0}}, u ⊆ B n → tag n u = tag n v → u ⊆ v := by
    intro u v hu h y hy
    have : y ∈ tag n v := h ▸ mem_insert_of_mem _ (mem_insert_of_mem _ hy)
    rcases mem_insert_iff.mp this with h1 | h1
    · exact absurd (h1 ▸ hu hy) (not_mem_V_self _)
    · rcases mem_insert_iff.mp h1 with h2 | h2
      · exact absurd (h2 ▸ hu hy) (singleton_V_not_mem _)
      · exact h2
  exact ZFSet.ext fun y => ⟨fun hy => key hu h hy, fun hy => key hv h.symm hy⟩

theorem cast_lt_cast {a b : ℕ} (h : a < b) : ω + (a : Ordinal.{0}) < ω + (b : Ordinal.{0}) :=
  (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr h)

theorem omega_nat_lt (a : ℕ) : ω + (a : Ordinal.{0}) < ω + ω :=
  (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 a)

theorem tag_subset (n : ℕ) {u : ZFSet.{0}} (hu : u ⊆ B n) :
    tag n u ⊆ V_ (ω + ((n + 2 : ℕ) : Ordinal)) := by
  intro y hy
  rcases mem_insert_iff.mp hy with h1 | h1
  · rw [h1]; exact vonNeumann_mem_of_lt (cast_lt_cast (by omega))
  · rcases mem_insert_iff.mp h1 with h2 | h2
    · rw [h2, mem_vonNeumann, rank_singleton, rank_vonNeumann]
      calc Order.succ (ω + (n : Ordinal.{0})) = ω + ((n + 1 : ℕ) : Ordinal) := by
            rw [Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
        _ < _ := cast_lt_cast (by omega)
    · exact vonNeumann_subset_of_le (le_of_lt (cast_lt_cast (by omega))) (hu h2)

theorem singleton_mem_V {y : ZFSet.{0}} {o : Ordinal.{0}} (h : y ∈ V_ o) : ({y} : ZFSet.{0}) ∈ V_ (o + 1) := by
  rw [mem_vonNeumann] at h ⊢
  rw [rank_singleton, ← Order.succ_eq_add_one]
  exact Order.succ_lt_succ h

theorem S_mem {t : ZFSet.{0}} {o : Ordinal.{0}} (h : t ∈ V_ o) (n : ℕ) : S n t ∈ V_ (o + n) := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero]; exact h
  | succ n ih => rw [S_succ, Nat.cast_succ, ← add_assoc]; exact singleton_mem_V ih

/-- The domain: a choice of a subset of `V_(ω+n)` for every `n`. -/
abbrev D : Type 1 := ∀ n : ℕ, {u : ZFSet.{0} // u ⊆ B n}

/-- The `n`-th coordinate, buried `n` singletons deep. -/
noncomputable def w (f : D) (n : ℕ) : ZFSet.{0} := S n (tag n (f n).1)

/-- The set coding `f`. -/
noncomputable def X (f : D) : ZFSet.{0} := range (w f)

theorem w_mem (f : D) (n : ℕ) : w f n ∈ V_ (ω + ω) := by
  have ht : tag n (f n).1 ∈ V_ (ω + ((n + 3 : ℕ) : Ordinal)) := by
    rw [mem_vonNeumann]
    exact lt_of_le_of_lt (subset_vonNeumann.mp (tag_subset n (f n).2)) (cast_lt_cast (by omega))
  have := S_mem ht n
  rw [mem_vonNeumann] at this ⊢
  rw [add_assoc, ← Nat.cast_add] at this
  exact this.trans (omega_nat_lt _)

theorem sUnion_range' (g : ℕ → ZFSet.{0}) : ⋃₀ range g = ⋃ n, g n := by
  ext z
  simp only [mem_sUnion, mem_range, mem_iUnion]
  constructor
  · rintro ⟨t, ⟨n, rfl⟩, hz⟩; exact ⟨n, hz⟩
  · rintro ⟨n, hz⟩; exact ⟨g n, ⟨n, rfl⟩, hz⟩

theorem sUnion_iUnion' (g : ℕ → ZFSet.{0}) : ⋃₀ (⋃ n, g n) = ⋃ n, ⋃₀ g n := by
  ext z
  simp only [mem_sUnion, mem_iUnion]
  constructor
  · rintro ⟨t, ⟨n, ht⟩, hz⟩; exact ⟨n, t, ht, hz⟩
  · rintro ⟨n, t, ht, hz⟩; exact ⟨t, ⟨n, ht⟩, hz⟩

theorem U_range (g : ℕ → ZFSet.{0}) (j : ℕ) : U (j + 1) (range g) = ⋃ n, U j (g n) := by
  induction j with
  | zero => rw [U_succ', U_zero, sUnion_range']; rfl
  | succ j ih =>
    rw [U_succ', ih, sUnion_iUnion']
    exact congrArg (fun h : ℕ → ZFSet.{0} => ⋃ n, h n) (funext fun n => (U_succ' j (g n)).symm)

/-- The `j`-fold union of the `n`-th coordinate is small, uniformly in `n`. -/
theorem card_U_w (f : D) (j n : ℕ) : card (U j (w f n)) ≤ preBeth (ω + ((j + 2 : ℕ) : Ordinal)) := by
  have one_le : (1 : Cardinal.{0}) ≤ preBeth (ω + ((j + 2 : ℕ) : Ordinal)) :=
    (one_le_aleph0).trans (by rw [← preBeth_omega]; exact preBeth_mono (by simp))
  rcases lt_or_ge j n with hjn | hjn
  · obtain ⟨i, rfl⟩ : ∃ i, n = j + (i + 1) := ⟨n - j - 1, by omega⟩
    rw [w, U_S, S_succ, card_singleton]
    exact one_le
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + n := ⟨j - n, by omega⟩
    rw [w, U_add, U_S_self]
    calc card (U i (tag n (f n).1)) ≤ card (V_ (ω + ((n + 2 : ℕ) : Ordinal))) :=
          card_mono (U_subset_V (tag_subset n (f n).2) i)
      _ = preBeth (ω + ((n + 2 : ℕ) : Ordinal)) := card_vonNeumann _
      _ ≤ _ := preBeth_mono ((add_le_add_iff_left _).mpr (Nat.cast_le.mpr (by omega)))

theorem aleph0_lt_κ : ℵ₀ < κ := by
  rw [← preBeth_omega]
  exact preBeth_strictMono (lt_add_of_pos_right _ omega0_pos)

theorem preBeth_nat_lt_κ (a : ℕ) : preBeth (ω + (a : Ordinal.{0})) < κ :=
  preBeth_strictMono (omega_nat_lt a)

theorem X_good (f : D) : Good (X f) := by
  intro k
  cases k with
  | zero =>
    rw [U_zero]
    have h := lift_card_range_le (f := w f)
    simp only [Cardinal.lift_id, mk_nat] at h
    exact h.trans_lt aleph0_lt_κ
  | succ j =>
    rw [X, U_range]
    have h := lift_card_iUnion_le_sum_card (f := fun n => U j (w f n))
    simp only [Cardinal.lift_id] at h
    calc card (⋃ n, U j (w f n)) ≤ sum fun n => card (U j (w f n)) := h
      _ ≤ sum fun _ : ℕ => preBeth (ω + ((j + 2 : ℕ) : Ordinal)) :=
          sum_le_sum _ _ fun n => card_U_w f j n
      _ = ℵ₀ * preBeth (ω + ((j + 2 : ℕ) : Ordinal)) := by
          rw [sum_const, mk_nat, lift_aleph0, Cardinal.lift_id]
      _ < κ := mul_lt_of_lt aleph0_le_κ aleph0_lt_κ (preBeth_nat_lt_κ _)

theorem X_mem_H (f : D) : X f ∈ H := by
  refine mem_H.mpr ⟨?_, X_good f⟩
  have hsub : X f ⊆ V_ (ω + ω) := fun z hz => by
    obtain ⟨n, rfl⟩ := mem_range.mp hz
    exact w_mem f n
  rw [mem_vonNeumann]
  exact lt_of_le_of_lt (subset_vonNeumann.mp hsub) (lt_add_of_pos_right _ omega0_pos)

theorem X_injective : Function.Injective X := by
  intro f g h
  funext n
  have hmem : w f n ∈ X g := h ▸ mem_range_self n
  obtain ⟨m, hm⟩ := mem_range.mp hmem
  obtain ⟨hmn, htag⟩ := S_inj (tag_NS m _) (tag_NS n _) hm
  subst hmn
  exact Subtype.ext (tag_inj (g m).2 (f m).2 htag).symm

theorem κ_le_sum : κ ≤ sum fun n : ℕ => preBeth (ω + (n : Ordinal.{0})) := by
  rw [κ, preBeth_limit (isSuccLimit_add _ isSuccLimit_omega0).isSuccPrelimit]
  refine ciSup_le' fun a => ?_
  obtain ⟨n, hn⟩ := lt_add_nat a.2
  exact (preBeth_mono hn.le).trans (le_sum (fun n : ℕ => preBeth (ω + (n : Ordinal.{0}))) n)

theorem card_coord (n : ℕ) : #{u : ZFSet.{0} // u ⊆ B n} = lift.{1} (2 ^ preBeth (ω + (n : Ordinal.{0}))) := by
  rw [← card_vonNeumann, ← card_powerset, ← cardinalMk_coe_sort]
  exact mk_congr (Equiv.subtypeEquivRight fun u => mem_powerset.symm)

/-- **Lower bound** (König): `ℶ_ω < |H|`. -/
theorem κ_lt_card_H : κ < card H := by
  have hD : #D ≤ lift.{1} (card H) := by
    rw [← cardinalMk_coe_sort]
    exact mk_le_of_injective (f := fun f => (⟨X f, X_mem_H f⟩ : (H : Type 1)))
      fun f g h => X_injective (congrArg Subtype.val h)
  have hK : lift.{1} κ < #D := by
    calc lift.{1} κ ≤ lift.{1} (sum fun n : ℕ => preBeth (ω + (n : Ordinal.{0}))) :=
          Cardinal.lift_le.mpr κ_le_sum
      _ = sum fun n : ℕ => lift.{1} (preBeth (ω + (n : Ordinal.{0}))) := lift_sum _
      _ < prod fun n : ℕ => lift.{1} (2 ^ preBeth (ω + (n : Ordinal.{0}))) :=
          sum_lt_prod _ _ fun n => Cardinal.lift_lt.mpr (cantor _)
      _ = #D := by rw [mk_pi]; simp only [card_coord]
  exact Cardinal.lift_lt.mp (hK.trans_le hD)

/-! ## The verdict -/

/-- **Statement 40 is false on Badiou's own definition of "inaccessible"**
(dictionary, p. 581). `H` is a world in Badiou's sense (transitive, closed
under dissemination and totalization), every being in it is smaller than
`ℶ_ω`, yet `H` is larger than `ℶ_ω` and at most `2^ℶ_ω`. So the smaller
cardinal `ℶ_ω` reaches `|H|` by one totalization: `|H|` is not
Badiou-inaccessible. -/
theorem statement40_false :
    IsClosedWorld H ∧ (∀ z ∈ H, card z < κ) ∧ κ < card H ∧ card H ≤ 2 ^ κ ∧
      ¬ Audit.IsBadiouInaccessible (card H) :=
  ⟨H_closed, fun _ hz => card_lt_of_mem_H hz, κ_lt_card_H, card_H_le,
    fun h => absurd (h.2.isStrongPrelimit κ_lt_card_H) (not_lt.mpr card_H_le)⟩

/-- In words: not every world is measured by a Badiou-inaccessible
cardinal. -/
theorem exists_world_not_badiouInaccessible :
    ∃ m : ZFSet.{0}, IsClosedWorld m ∧ ¬ Audit.IsBadiouInaccessible (card m) :=
  ⟨H, statement40_false.1, statement40_false.2.2.2.2⟩

end Inaccessible

end LogicsOfWorlds
