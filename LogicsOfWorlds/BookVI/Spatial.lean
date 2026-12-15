import LogicsOfWorlds.BookVI.Atonic
import LogicsOfWorlds.BookVI.Tensed

/-!
# Book VI: when do points summarize a world?

Badiou calls the points "the topological summary of the transcendental. They
space out the world" (p. 415), and says that "every world may be considered
as a topological space once it is thought in terms of the points" (p. 414).
A degree `p` is summarized by its positivation `Pp`, the set of points that
affirm it. The question the text leaves open is whether this summary is
*faithful*: do different degrees have different positivations? This is the
standard notion of a frame with *enough points* (a spatial frame).

* `enoughPoints_iff`: enough points iff whenever `p ≰ q` some point affirms
  `p` and denies `q`.
* Atonic nontrivial worlds never have enough points
  (`not_enoughPoints_of_atonic`); in particular the explicit atonic world of
  `Atonic.lean` (`Tree.world_not_enoughPoints`).
* Complete chains have enough points (`chain_enoughPoints`), and so does the
  intuitionistic tree world (`Tree.degrees_enoughPoints`).
* **Classical worlds.** A classical world has enough points iff it is atomic,
  i.e. every nonzero degree dominates an isolate (`enoughPoints_iff_atomic`).
  Every set of points is a positivation (`pos_surjective`), so **the space of
  points of a classical world is discrete**: `Int A = A` for every `A`
  (`classical_Int_eq`). And a classical world with enough points *is* the
  power set of its points (`classicalRepr`): Badiou's example `P(E)` is the
  only kind of classical world that its points summarize.
-/

namespace LogicsOfWorlds

namespace BookVI

open Set

section General

variable {T : Type*} [Order.Frame T]

/-- A world has **enough points** when its points summarize it faithfully:
distinct degrees have distinct positivations. -/
def EnoughPoints (T : Type*) [Order.Frame T] : Prop := Function.Injective (pos (T := T))

theorem pos_sup (p q : T) : pos (p ⊔ q) = pos p ∪ pos q := ext fun x => x.map_sup p q

theorem pos_mono {p q : T} (h : p ≤ q) : pos p ⊆ pos q := fun x => x.mono h

theorem enoughPoints_iff :
    EnoughPoints T ↔ ∀ p q : T, ¬ p ≤ q → ∃ x : Point T, x.φ p ∧ ¬ x.φ q := by
  constructor
  · intro h p q hpq
    by_contra hne
    push Not at hne
    apply hpq
    have : pos (p ⊔ q) = pos q := by
      rw [pos_sup]; exact union_eq_right.mpr hne
    exact sup_eq_right.mp (h this)
  · intro h p q hpq
    have key : ∀ p q : T, pos p = pos q → p ≤ q := fun p q hpq => by
      by_contra h1
      obtain ⟨x, hp, hq⟩ := h p q h1
      exact hq (show x ∈ pos q from hpq ▸ hp)
    exact le_antisymm (key p q hpq) (key q p hpq.symm)

/-- With enough points, the order of degrees is the inclusion of
positivations. -/
theorem EnoughPoints.pos_le_iff (h : EnoughPoints T) {p q : T} : pos p ⊆ pos q ↔ p ≤ q := by
  refine ⟨fun hpq => ?_, pos_mono⟩
  have : pos (p ⊔ q) = pos q := by rw [pos_sup]; exact union_eq_right.mpr hpq
  exact sup_eq_right.mp (h this)

/-- **An atonic world is summarized by nothing**: its points cannot tell `M`
from `µ`. -/
theorem not_enoughPoints_of_atonic [IsEmpty (Point T)] (h : (⊤ : T) ≠ ⊥) :
    ¬ EnoughPoints T := fun he =>
  h (he (by ext x; exact isEmptyElim x))

/-- Complete chains of degrees have enough points (the thresholds). -/
theorem chain_enoughPoints {L : Type*} [CompleteLinearOrder L] : EnoughPoints L :=
  enoughPoints_iff.mpr fun p q hpq => by
    have hqp : q < p := not_le.mp hpq
    exact ⟨threshold ⟨q, (hqp.trans_le le_top).ne⟩, hqp, lt_irrefl q⟩

end General

section Classical

variable {B : Type*} [CompleteBooleanAlgebra B]

/-- In a classical world a point affirms exactly the degrees above its
isolate `¬ΣE₀`. -/
theorem Point.φ_iff_isolate (x : Point B) (p : B) : x.φ p ↔ x.zeroEnvᶜ ≤ p := by
  have h : (ofIsolate (isolate_of_point x)).φ p = x.φ p := by rw [ofIsolate_zeroEnv x]
  rw [← h]
  rfl

theorem Point.φ_isolate (x : Point B) : x.φ x.zeroEnvᶜ :=
  (x.φ_iff_isolate _).mpr le_rfl

/-- The isolate of a point is affirmed by that point alone. -/
theorem pos_isolate (x : Point B) : pos x.zeroEnvᶜ = {x} := by
  ext y
  rw [mem_singleton_iff]
  constructor
  · intro hy
    have hle : y.zeroEnvᶜ ≤ x.zeroEnvᶜ := (y.φ_iff_isolate _).mp hy
    rcases (isolate_of_point x).le_iff.mp hle with h0 | h0
    · exact absurd h0 (isolate_of_point y).1
    · exact Point.zeroEnv_injective (compl_injective h0)
  · intro h
    rw [h]
    exact x.φ_isolate

/-- **Every set of points of a classical world is a positivation.** -/
theorem pos_surjective : Function.Surjective (pos (T := B)) := by
  intro S
  refine ⟨sSup ((fun x : Point B => x.zeroEnvᶜ) '' S), ?_⟩
  rw [pos_sSup, biUnion_image]
  simp_rw [pos_isolate]
  exact biUnion_of_singleton S

/-- **The space of points of a classical world is discrete**: every group of
points is its own interior. Badiou's distinction between "being in" (`Int`)
and "being an element of" (p. 441) collapses in classical worlds. -/
theorem classical_Int_eq (A : Set (Point B)) : Int A = A := by
  apply Subset.antisymm (int2 A)
  intro x hx
  exact mem_Int.mpr ⟨x.zeroEnvᶜ, x.φ_isolate, by
    rw [pos_isolate]; exact singleton_subset_iff.mpr hx⟩

/-- **A classical world has enough points iff it is atomic**: every nonzero
degree dominates an isolate. -/
theorem enoughPoints_iff_atomic : EnoughPoints B ↔ IsAtomic B := by
  rw [enoughPoints_iff]
  constructor
  · intro h
    refine ⟨fun b => ?_⟩
    by_cases hb : b = ⊥
    · exact Or.inl hb
    · right
      obtain ⟨x, hx, -⟩ := h b ⊥ (fun h' => hb (le_bot_iff.mp h'))
      exact ⟨_, isolate_of_point x, (x.φ_iff_isolate b).mp hx⟩
  · intro h p q hpq
    have hne : p ⊓ qᶜ ≠ ⊥ := fun h0 => hpq (sdiff_eq_bot_iff.mp (by rwa [_root_.sdiff_eq]))
    obtain ⟨i, hi, hile⟩ := (h.eq_bot_or_exists_atom_le _).resolve_left hne
    refine ⟨ofIsolate hi, hile.trans inf_le_left, fun hq => hi.1 ?_⟩
    have h2 : i ≤ qᶜ ⊓ q := le_inf (hile.trans inf_le_right) hq
    rw [compl_inf_self] at h2
    exact le_bot_iff.mp h2

/-- **A classical world summarized by its points is a power set**: the
positivation map is an order isomorphism onto all sets of points. -/
noncomputable def classicalRepr (h : EnoughPoints B) : B ≃o Set (Point B) where
  toEquiv := Equiv.ofBijective pos ⟨h, pos_surjective⟩
  map_rel_iff' := h.pos_le_iff

/-- Badiou's tensed example `P(E)` does have enough points. -/
theorem powerset_enoughPoints (E : Type*) : EnoughPoints (Set E) :=
  enoughPoints_iff_atomic.mpr inferInstance

end Classical

namespace Tree

/-- The intuitionistic tree world has enough points: the histories. -/
theorem degrees_enoughPoints : EnoughPoints Degrees :=
  enoughPoints_iff.mpr fun a b hab => by
    obtain ⟨x, hxa, hxb⟩ : ∃ x, x ∈ a ∧ x ∉ b := by
      by_contra h
      push Not at h
      exact hab fun x hx => h x hx
    exact ⟨historyPoint x, hxa, hxb⟩

/-- Its classical shadow has none. -/
theorem world_not_enoughPoints : ¬ EnoughPoints World :=
  have := atonic
  not_enoughPoints_of_atonic nontrivial

/-- **In the intuitionistic tree world "being in" and "being an element of"
really differ** (p. 441): the single history point of the empty history is
not an interior point of its own singleton, since every degree containing
`[]` contains all its continuations. Contrast `classical_Int_eq`. -/
theorem Int_singleton_root : Int ({historyPoint []} : Set (Point Degrees)) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hxA : x ∈ ({historyPoint []} : Set (Point Degrees)) := int2 _ hx
  rw [mem_singleton_iff] at hxA
  subst hxA
  obtain ⟨p, hp, hsub⟩ := mem_Int.mp hx
  have hroot : ([] : Tree) ∈ p := hp
  have hcont : cons [] false ∈ p := p.lower (cons_le [] false) hroot
  have h1 : historyPoint (cons [] false) ∈ pos p := hcont
  have h2 := mem_singleton_iff.mp (hsub h1)
  exact List.cons_ne_nil false [] (historyPoint_injective h2)

theorem not_discrete : ∃ A : Set (Point Degrees), Int A ≠ A :=
  ⟨{historyPoint []}, by rw [Int_singleton_root]; exact (singleton_nonempty _).ne_empty.symm⟩

end Tree

end BookVI

end LogicsOfWorlds
