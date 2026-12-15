import LogicsOfWorlds.Transcendental
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.Atoms
import Mathlib.Topology.Closure
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Order

/-!
# Book VI, Section 3: the topological structure of the points of a world
(LoW pp. 437–447)

"We call 'point' of `T` a surjective homomorphism of `T` on `T0`. Or: a point
of `T` is a surjective `∩`-`Σ` function of `T` on `{0, 1}` considered as a
transcendental" (p. 438). Here `T0 = {0, 1}` is the transcendental of
ontology; we use Lean's `Prop`, whose conjunction is `∧` and whose envelope is
`∃`.

Contents:

* `Point`: Badiou's definition, and its equivalence with Mathlib's frame
  homomorphisms `T → Prop` (the points of the locale `T`).
* Exercises 1–2 (p. 439): points conserve order, `µ` and `M`. Badiou's
  side remark that points "conserve the reverse" is **false**
  (`reverse_not_conserved`).
* Positivations `Pp` and the interior `Int(A) = ∪ {Pp | Pp ⊆ A}`
  (pp. 441–443): the four axioms of the interior, and agreement with the
  topology whose open sets are the positivations. Badiou's verification of
  A-int3 omits the one step that needs the homomorphism property
  (`int3_needs_closure`).
* Atonic worlds (pp. 444–446): in a classical (Boolean) transcendental, a
  point gives an isolate. We prove Badiou's Lemmas 1–4 and the theorem, add
  the step he omits, and prove the converse (every isolate gives a point, in
  any transcendental).
* Tensed worlds (pp. 422, 446): "as many points as degrees". No finite and no
  Boolean transcendental is tensed, and no transcendental at all has as many
  isolates as degrees. In particular Badiou's own example, the power set
  `P(E)`, is not tensed.
-/

namespace LogicsOfWorlds

namespace BookVI

open Set

/-! ## Points (p. 438) -/

/-- A **point** of `T` (p. 438): a function `φ : T → {0, 1}` conserving
conjunction and envelope, and surjective. -/
@[ext]
structure Point (T : Type*) [Order.Frame T] where
  φ : T → Prop
  map_inf : ∀ p q, φ (p ⊓ q) ↔ φ p ∧ φ q
  map_sSup : ∀ B : Set T, φ (sSup B) ↔ ∃ p ∈ B, φ p
  surj : (∃ p, φ p) ∧ (∃ q, ¬ φ q)

variable {T : Type*} [Order.Frame T]

namespace Point

variable (x : Point T)

/-- **Ex. 1** (p. 439): a point conserves order. -/
theorem mono {p q : T} (h : p ≤ q) : x.φ p → x.φ q := fun hp =>
  ((x.map_inf p q).mp (by rwa [inf_eq_left.mpr h])).2

/-- **Ex. 2** (p. 439): `φ(µ) = 0`. This needs only the conservation of the
envelope, since `µ = Σ∅`. -/
theorem not_bot : ¬ x.φ ⊥ := by
  rw [← sSup_empty, x.map_sSup]
  simp

/-- **Ex. 2** (p. 439): `φ(M) = 1`. This one needs surjectivity. -/
theorem top : x.φ ⊤ := by
  obtain ⟨p, hp⟩ := x.surj.1
  exact x.mono le_top hp

theorem map_sup (p q : T) : x.φ (p ⊔ q) ↔ x.φ p ∨ x.φ q := by
  rw [← sSup_pair, x.map_sSup]
  simp

/-- Badiou's points are exactly the frame homomorphisms `T → Prop`, i.e. the
points of `T` as a locale (Mathlib's `PT T`). -/
def toFrameHom : FrameHom T Prop where
  toFun := x.φ
  map_inf' p q := propext (x.map_inf p q)
  map_top' := propext ⟨fun _ => trivial, fun _ => x.top⟩
  map_sSup' B := by
    apply propext
    rw [x.map_sSup, sSup_Prop_eq]
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨x.φ p, ⟨p, hp, rfl⟩, h⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
      exact ⟨p, hp, h⟩

/-- Conversely every frame homomorphism to `Prop` is a point: surjectivity is
automatic. -/
def ofFrameHom (f : FrameHom T Prop) : Point T where
  φ := f
  map_inf p q := Iff.of_eq (InfHomClass.map_inf f p q)
  map_sSup B := by
    rw [sSupHomClass.map_sSup, sSup_Prop_eq]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
      exact ⟨p, hp, h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨f p, ⟨p, hp, rfl⟩, h⟩
  surj := ⟨⟨⊤, by rw [TopHomClass.map_top]; trivial⟩, ⟨⊥, by rw [BotHomClass.map_bot]; exact id⟩⟩

/-- `Point T ≃ FrameHom T Prop`. -/
def equivFrameHom : Point T ≃ FrameHom T Prop where
  toFun := toFrameHom
  invFun := ofFrameHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lemma 1** (p. 444): if `φ(p) = 1` then `φ(¬p) = 0`. -/
theorem not_compl {p : T} (hp : x.φ p) : ¬ x.φ pᶜ := fun hc =>
  x.not_bot (by rw [← inf_compl_eq_bot (a := p)]; exact (x.map_inf _ _).mpr ⟨hp, hc⟩)

end Point

/-! ## Points do not conserve the reverse

Badiou: "by conserving the envelope, the conjunction and the minimum, a
surjective homomorphism conserves the reverse. Now, `M` is equal, by
definition, to `¬µ`. Therefore, a surjective homomorphism conserves the
maximum" (p. 439–440). The conclusion is right (`Point.top`), but the
premise is false. In the three-degree chain `µ < m < M`, the point
"is the degree maximal?" sends `m` to `0`, so `¬φ(m) = 1`, while
`¬m = µ` is sent to `0`. Frame homomorphisms conserve the reverse only in
special cases (for instance between Boolean transcendentals). -/

namespace Chain3

/-- In `Fin 3`, the top degree is `2`. -/
theorem two_eq_top : (2 : Fin 3) = ⊤ := rfl

theorem sSup_eq_two_iff (B : Set (Fin 3)) : sSup B = 2 ↔ ∃ p ∈ B, p = 2 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : sSup B ≤ 1 := sSup_le fun b hb => by
      have := hne b hb
      have hb2 : b.val ≠ 2 := fun h' => this (Fin.ext h')
      change b.val ≤ 1
      omega
    rw [h] at this
    exact absurd this (by decide)
  · rintro ⟨p, hp, rfl⟩
    rw [two_eq_top]
    exact top_le_iff.mp (le_sSup hp)

/-- The point "is the degree maximal?". -/
def top : Point (Fin 3) where
  φ p := p = 2
  map_inf p q := by
    change min p q = 2 ↔ p = 2 ∧ q = 2
    rcases le_total p q with h | h
    · rw [min_eq_left h]
      exact ⟨fun hp => ⟨hp, le_antisymm (Fin.le_last _) (hp ▸ h)⟩, fun h => h.1⟩
    · rw [min_eq_right h]
      exact ⟨fun hq => ⟨le_antisymm (Fin.le_last _) (hq ▸ h), hq⟩, fun h => h.2⟩
  map_sSup B := sSup_eq_two_iff B
  surj := ⟨⟨2, rfl⟩, ⟨0, by decide⟩⟩

theorem compl_one : (1 : Fin 3)ᶜ = ⊥ := by
  rcases le_total (1 : Fin 3)ᶜ 1 with h | h
  · rw [← inf_eq_left.mpr h, compl_inf_self]
  · exact absurd (by rw [← inf_eq_left.mpr h, inf_compl_self] : (1 : Fin 3) = ⊥) (by decide)

/-- **Points do not conserve the reverse**: `φ(¬m) ≠ ¬φ(m)`. -/
theorem reverse_not_conserved : ¬ (top.φ (1 : Fin 3)ᶜ ↔ ¬ top.φ 1) := by
  rw [compl_one]
  change ¬ ((⊥ : Fin 3) = 2 ↔ ¬ (1 : Fin 3) = 2)
  decide

end Chain3

/-! ## Positivations and the interior (pp. 441–443) -/

/-- The **positivation** of `p` (p. 441): `Pp = {φ | φ(p) = 1}`. -/
def pos (p : T) : Set (Point T) := {x | x.φ p}

theorem pos_inf (p q : T) : pos (p ⊓ q) = pos p ∩ pos q :=
  ext fun x => x.map_inf p q

theorem pos_sSup (B : Set T) : pos (sSup B) = ⋃ p ∈ B, pos p :=
  ext fun x => by simp [pos, x.map_sSup]

theorem pos_top : pos (⊤ : T) = univ := eq_univ_of_forall fun x => x.top

/-- **Interior** (p. 442): `Int(A) = ∪ {Pp | Pp ⊆ A}`. -/
def Int (A : Set (Point T)) : Set (Point T) := ⋃₀ {U | ∃ p, U = pos p ∧ U ⊆ A}

theorem mem_Int {A : Set (Point T)} {x : Point T} :
    x ∈ Int A ↔ ∃ p, x.φ p ∧ pos p ⊆ A := by
  simp only [Int, mem_sUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨U, ⟨p, rfl, hU⟩, hx⟩; exact ⟨p, hx, hU⟩
  · rintro ⟨p, hx, hU⟩; exact ⟨pos p, ⟨p, rfl, hU⟩, hx⟩

/-- **A-int1** (p. 443): `Int(π(T)) = π(T)`. -/
theorem int1 : Int (univ : Set (Point T)) = univ :=
  eq_univ_of_forall fun x => mem_Int.mpr ⟨⊤, x.top, subset_univ _⟩

/-- **A-int2** (p. 442): `Int(A) ⊆ A`. -/
theorem int2 (A : Set (Point T)) : Int A ⊆ A := fun x hx => by
  obtain ⟨p, hx, hp⟩ := mem_Int.mp hx
  exact hp hx

/-- **A-int3** (p. 443): `Int(A ∩ B) = Int(A) ∩ Int(B)`.

**NOTE.** Badiou says this "immediately follows" from the definition. It does
not: the step from `x ∈ Pp ⊆ A` and `x ∈ Pq ⊆ B` to a positivation inside
`A ∩ B` containing `x` needs `Pp ∩ Pq = P(p ∩ q)`, i.e. that `φ` conserves
conjunction (`pos_inf`). For an arbitrary family of sets the equation fails
(`int3_needs_closure`). -/
theorem int3 (A B : Set (Point T)) : Int (A ∩ B) = Int A ∩ Int B := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨p, hx, hp⟩ := mem_Int.mp hx
    exact ⟨mem_Int.mpr ⟨p, hx, hp.trans inter_subset_left⟩,
      mem_Int.mpr ⟨p, hx, hp.trans inter_subset_right⟩⟩
  · rintro x ⟨hA, hB⟩
    obtain ⟨p, hxp, hp⟩ := mem_Int.mp hA
    obtain ⟨q, hxq, hq⟩ := mem_Int.mp hB
    refine mem_Int.mpr ⟨p ⊓ q, (x.map_inf p q).mpr ⟨hxp, hxq⟩, ?_⟩
    rw [pos_inf]
    exact inter_subset_inter hp hq

/-- **A-int4** (p. 443): `Int(Int(A)) = Int(A)`. -/
theorem int4 (A : Set (Point T)) : Int (Int A) = Int A := by
  apply Subset.antisymm (int2 _)
  intro x hx
  obtain ⟨p, hxp, hp⟩ := mem_Int.mp hx
  exact mem_Int.mpr ⟨p, hxp, fun y hy => mem_Int.mpr ⟨p, hy, hp⟩⟩

/-- The topology on the points whose open sets are the positivations. Every
union and every finite intersection of positivations is a positivation, so
these are exactly the open sets. (This is the topology Mathlib puts on the
points `PT T` of a locale.) -/
instance : TopologicalSpace (Point T) where
  IsOpen U := ∃ p, pos p = U
  isOpen_univ := ⟨⊤, pos_top⟩
  isOpen_inter := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p ⊓ q, pos_inf p q⟩
  isOpen_sUnion 𝒰 h𝒰 := by
    refine ⟨sSup {p | pos p ⊆ ⋃₀ 𝒰}, ?_⟩
    ext x
    change x.φ _ ↔ _
    rw [x.map_sSup]
    constructor
    · rintro ⟨p, hp, hx⟩
      exact hp hx
    · rintro ⟨U, hU, hx⟩
      obtain ⟨p, rfl⟩ := h𝒰 U hU
      exact ⟨p, subset_sUnion_of_mem hU, hx⟩

/-- **The points of a transcendental form a topological space** (p. 442):
Badiou's `Int` is the interior operator of this topology. -/
theorem interior_eq_Int (A : Set (Point T)) : interior A = Int A := by
  ext x
  rw [mem_interior, mem_Int]
  constructor
  · rintro ⟨U, hUA, ⟨p, rfl⟩, hx⟩; exact ⟨p, hx, hUA⟩
  · rintro ⟨p, hx, hp⟩; exact ⟨pos p, hp, ⟨p, rfl⟩, hx⟩

/-- Badiou's argument for A-int3, run on an arbitrary family of "positivations"
`F` instead of the real ones, is not valid: with `F = {{0, 1}, {1, 2}}` on
`{0, 1, 2}`, `Int({0,1} ∩ {1,2}) = ∅` but `Int{0,1} ∩ Int{1,2} = {1}`. So
the homomorphism property of points is essential to the theorem. -/
theorem int3_needs_closure :
    let F : Set (Set (Fin 3)) := {{0, 1}, {1, 2}}
    let I : Set (Fin 3) → Set (Fin 3) := fun A => ⋃₀ {U | U ∈ F ∧ U ⊆ A}
    I ({0, 1} ∩ {1, 2}) ≠ I {0, 1} ∩ I {1, 2} := by
  intro F I h
  have h1 : (1 : Fin 3) ∈ I {0, 1} ∩ I {1, 2} :=
    ⟨⟨{0, 1}, ⟨Or.inl rfl, subset_rfl⟩, by simp⟩, ⟨{1, 2}, ⟨Or.inr rfl, subset_rfl⟩, by simp⟩⟩
  rw [← h] at h1
  obtain ⟨U, ⟨hU, hUA⟩, -⟩ := h1
  rcases hU with rfl | rfl
  · have := hUA (show (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) by simp)
    simp at this
  · have := hUA (show (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) by simp)
    simp at this

/-! ## Points and isolates (pp. 444–446) -/

/-- An **isolate** (p. 444) is a degree `i ≠ µ` with nothing strictly between
`µ` and `i`: Mathlib's `IsAtom`. -/
abbrev IsIsolate (i : T) : Prop := IsAtom i

/-- **Every isolate gives a point**, in any transcendental: `φ(p) = 1` iff
`i ≤ p`. Badiou states this for power sets (p. 447); it holds in general,
by distributivity. -/
def ofIsolate {i : T} (hi : IsIsolate i) : Point T where
  φ p := i ≤ p
  map_inf _ _ := le_inf_iff
  map_sSup B := by
    constructor
    · intro h
      by_contra hne
      push Not at hne
      apply hi.1
      have : i = ⨆ b ∈ B, i ⊓ b := by rw [← inf_sSup_eq, inf_eq_left.mpr h]
      rw [this]
      refine iSup₂_eq_bot.mpr fun b hb => ?_
      rcases hi.le_iff.mp (inf_le_left : i ⊓ b ≤ i) with h0 | h0
      · exact h0
      · exact absurd (h0 ▸ inf_le_right) (hne b hb)
    · rintro ⟨p, hp, hip⟩
      exact le_sSup_of_le hp hip
  surj := ⟨⟨⊤, le_top⟩, ⟨⊥, fun h => hi.1 (le_bot_iff.mp h)⟩⟩

/-- The envelope of the degrees a point sends to `0`, `ΣE₀` (p. 445). -/
def Point.zeroEnv (x : Point T) : T := sSup {p | ¬ x.φ p}

theorem Point.not_zeroEnv (x : Point T) : ¬ x.φ x.zeroEnv := by
  rw [Point.zeroEnv, x.map_sSup]
  rintro ⟨p, hp, hx⟩
  exact hp hx

/-- A point is determined by `ΣE₀`: `φ(p) = 1 ↔ p ≰ ΣE₀`. -/
theorem Point.φ_iff (x : Point T) (p : T) : x.φ p ↔ ¬ p ≤ x.zeroEnv :=
  ⟨fun hp hle => x.not_zeroEnv (x.mono hle hp),
   fun h => by_contra fun hp => h (le_sSup hp)⟩

theorem Point.zeroEnv_injective : Function.Injective (Point.zeroEnv (T := T)) := by
  intro x y h
  ext p
  rw [x.φ_iff, y.φ_iff, h]

theorem Point.zeroEnv_ne_top (x : Point T) : x.zeroEnv ≠ ⊤ := fun h =>
  x.not_zeroEnv (h ▸ x.top)

section Classical

variable {B : Type*} [CompleteBooleanAlgebra B]

/-- **Lemma 2** (p. 445): in a classical transcendental, `p < q → ¬q < ¬p`. -/
theorem lemma2 {p q : B} (h : p < q) : qᶜ < pᶜ := compl_lt_compl_iff_lt.mpr h

/-- **Lemma 3** (p. 445): in a classical transcendental, `¬p ≤ p → p = M`. -/
theorem lemma3 {p : B} (h : pᶜ ≤ p) : p = ⊤ :=
  top_le_iff.mp (by rw [← sup_compl_eq_top (x := p)]; exact sup_le le_rfl h)

/-- **Lemma 4** (p. 445): there is no degree strictly between `ΣE₀` and `M`. -/
theorem lemma4 (x : Point B) : ¬ ∃ q, x.zeroEnv < q ∧ q < ⊤ := by
  rintro ⟨q, h1, h2⟩
  have hq : x.φ q := (x.φ_iff q).mpr (not_le_of_gt h1)
  have hc : qᶜ ≤ x.zeroEnv := le_sSup (x.not_compl hq)
  exact h2.ne (lemma3 (hc.trans h1.le))

/-- **Theorem** (p. 445–446): if a classical transcendental admits a point,
then `¬ΣE₀` is an isolate.

**NOTE.** Badiou shows that nothing lies strictly between `µ` and `¬ΣE₀`, but
never checks that `¬ΣE₀ ≠ µ`, which an isolate requires. It holds because
`φ(ΣE₀) = 0` while `φ(M) = 1`, so `ΣE₀ ≠ M` (`zeroEnv_ne_top`). -/
theorem isolate_of_point (x : Point B) : IsIsolate x.zeroEnvᶜ := by
  refine ⟨fun h => x.zeroEnv_ne_top (compl_eq_bot.mp h), fun q hq => ?_⟩
  by_contra hne
  have h1 : ⊥ < q := bot_lt_iff_ne_bot.mpr hne
  -- by Lemma 2, `¬¬ΣE₀ < ¬q < ¬µ = M`, and by double negation `ΣE₀ < ¬q < M`
  have h2 := lemma2 hq
  have h3 := lemma2 h1
  rw [compl_compl] at h2
  rw [compl_bot] at h3
  exact lemma4 x ⟨qᶜ, h2, h3⟩

/-- **Atonic classical worlds** (p. 444): a classical transcendental without
isolates has no points. -/
theorem atonic_of_no_isolate (h : ∀ i : B, ¬ IsIsolate i) : IsEmpty (Point B) :=
  ⟨fun x => h _ (isolate_of_point x)⟩

/-- In a classical transcendental the points are exactly the isolates. -/
theorem ofIsolate_zeroEnv (x : Point B) : ofIsolate (isolate_of_point x) = x := by
  ext p
  change x.zeroEnvᶜ ≤ p ↔ x.φ p
  rw [x.φ_iff]
  constructor
  · intro h hp
    have : x.zeroEnvᶜ ≤ x.zeroEnv := h.trans hp
    exact x.zeroEnv_ne_top (lemma3 this)
  · intro h
    rw [compl_le_iff_compl_le]
    exact le_sSup (x.not_compl ((x.φ_iff p).mpr h))

/-- In a classical transcendental there are at most as many points as
isolates (in fact exactly as many, by `ofIsolate` and `ofIsolate_zeroEnv`). -/
theorem card_points_le_isolates :
    Cardinal.mk (Point B) ≤ Cardinal.mk {i : B // IsIsolate i} :=
  Cardinal.mk_le_of_injective (f := fun x => ⟨x.zeroEnvᶜ, isolate_of_point x⟩)
    fun _ _ h => Point.zeroEnv_injective (compl_injective (congrArg Subtype.val h))

end Classical

/-! ## Tensed worlds (pp. 422, 446)

"It is equally possible for a transcendental to have as many [isolates] as it
has degrees. Such is the disposition of tensed worlds" (p. 422). "A tensed
world is a world which has as many points as there are degrees in its
transcendental" (p. 446). Badiou's example is the power set `P(E)`, of which he
says "we thus have as many points as there are elements of `E`" (p. 447).
But by Cantor's theorem `P(E)` has more degrees than `E` has elements. -/

/-- A family of isolates is recovered from its envelope. -/
theorem isolate_mem_iff (S : Set {i : T // IsIsolate i}) (i : {i : T // IsIsolate i}) :
    i ∈ S ↔ i.1 ≤ sSup (Subtype.val '' S) := by
  constructor
  · intro h
    exact le_sSup ⟨i, h, rfl⟩
  · intro h
    by_contra hni
    apply i.2.1
    have : i.1 = ⨆ b ∈ Subtype.val '' S, i.1 ⊓ b := by rw [← inf_sSup_eq, inf_eq_left.mpr h]
    rw [this]
    refine iSup₂_eq_bot.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    rcases i.2.le_iff.mp (inf_le_left : i.1 ⊓ j.1 ≤ i.1) with h0 | h0
    · exact h0
    · exfalso
      have hij : i.1 ≤ j.1 := h0 ▸ inf_le_right
      have hij' : i = j := Subtype.ext ((j.2.le_iff_eq i.2.1).mp hij)
      exact hni (by rw [hij']; exact hj)

theorem isolates_sSup_injective :
    Function.Injective (fun S : Set {i : T // IsIsolate i} => sSup (Subtype.val '' S)) := by
  intro S S' h
  ext i
  rw [isolate_mem_iff, isolate_mem_iff]
  simp only at h
  rw [h]

/-- **No transcendental has as many isolates as degrees** (against p. 422):
distinct families of isolates have distinct envelopes, so there are at least
`2^κ` degrees when there are `κ` isolates, and `κ < 2^κ`. -/
theorem card_isolates_lt : Cardinal.mk {i : T // IsIsolate i} < Cardinal.mk T :=
  calc Cardinal.mk {i : T // IsIsolate i}
      < 2 ^ Cardinal.mk {i : T // IsIsolate i} := Cardinal.cantor _
    _ = Cardinal.mk (Set {i : T // IsIsolate i}) := Cardinal.mk_set.symm
    _ ≤ Cardinal.mk T := Cardinal.mk_le_of_injective isolates_sSup_injective

/-- There are never more points than degrees: a point is determined by
`ΣE₀`. -/
theorem card_points_le : Cardinal.mk (Point T) ≤ Cardinal.mk T :=
  Cardinal.mk_le_of_injective Point.zeroEnv_injective

/-- A **tensed** transcendental (p. 446): as many points as degrees. -/
def IsTensed (T : Type*) [Order.Frame T] : Prop := Cardinal.mk (Point T) = Cardinal.mk T

/-- **No finite world is tensed**: `ΣE₀` is never `M`, so a finite
transcendental has fewer points than degrees. -/
theorem not_tensed_of_finite [Finite T] : ¬ IsTensed T := by
  intro h
  have hinj : Function.Injective
      (fun x : Point T => (⟨x.zeroEnv, x.zeroEnv_ne_top⟩ : {p : T // p ≠ ⊤})) :=
    fun x y hxy => Point.zeroEnv_injective (congrArg Subtype.val hxy)
  have h1 : Nat.card (Point T) ≤ Nat.card {p : T // p ≠ ⊤} :=
    Nat.card_le_card_of_injective _ hinj
  have h2 : Nat.card {p : T // p ≠ ⊤} < Nat.card T :=
    Finite.card_subtype_lt (x := ⊤) (by simp)
  have h3 : Nat.card (Point T) = Nat.card T := by
    unfold Nat.card
    rw [h]
  omega

/-- **No classical world is tensed**: points correspond to isolates, and
there are fewer isolates than degrees. -/
theorem not_tensed_classical {B : Type*} [CompleteBooleanAlgebra B] : ¬ IsTensed B :=
  fun h => (lt_of_le_of_lt card_points_le_isolates card_isolates_lt).ne h

/-- In particular Badiou's example of a tensed world, the power set `P(E)`
(p. 446–447), is not tensed. -/
theorem powerset_not_tensed (E : Type*) : ¬ IsTensed (Set E) := not_tensed_classical

/-- Badiou's points of `P(E)` (p. 447), `φ_e(A) = 1 ↔ e ∈ A`, are pairwise
distinct: there are as many of them as elements of `E`. -/
theorem powerset_points_injective (E : Type*) :
    Function.Injective (fun e : E => ofIsolate (Set.isAtom_singleton e)) := by
  intro e e' h
  have : (ofIsolate (Set.isAtom_singleton e')).φ {e} := by
    have h' : ofIsolate (Set.isAtom_singleton e) = ofIsolate (Set.isAtom_singleton e') := h
    rw [← h']
    exact le_rfl
  exact (Set.singleton_subset_singleton.mp this).symm

end BookVI

end LogicsOfWorlds
