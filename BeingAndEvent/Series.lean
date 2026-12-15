/-
Being and Event, Meditation 33: Badiou's running example of conditions, the
finite series of 0s and 1s (Cohen's conditions), with `true` for the mark 1
and `false` for the mark 0. A series dominates another when it extends it.

We check each of the claims Badiou makes about this example (p. 363–371), and
show that a generic part determines an infinite 0/1 sequence that differs from
every sequence the situation can discern: Cohen's new real.
-/
import BeingAndEvent.Generic

namespace BeingAndEvent

/-- Badiou's conditions: finite series of marks. -/
@[ext] structure Series where
  /-- The marks of the series, in order. -/
  marks : List Bool

namespace Series

instance : PartialOrder Series where
  le s t := s.marks <+: t.marks
  le_refl s := List.prefix_refl s.marks
  le_trans _ _ _ h₁ h₂ := List.IsPrefix.trans h₁ h₂
  le_antisymm _ _ h₁ h₂ :=
    Series.ext (List.IsPrefix.eq_of_length h₁ (le_antisymm h₁.length_le h₂.length_le))

theorem le_iff {s t : Series} : s ≤ t ↔ s.marks <+: t.marks := Iff.rfl

/-- The empty series: Badiou's minimal condition, "which teaches us nothing". -/
instance : OrderBot Series where
  bot := ⟨[]⟩
  bot_le s := List.nil_prefix (l := s.marks)

/-- Extend a series by one mark. -/
def snoc (s : Series) (b : Bool) : Series := ⟨s.marks ++ [b]⟩

theorem le_snoc (s : Series) (b : Bool) : s ≤ snoc s b := List.prefix_append _ _

/-- Extend a series by a list of marks. -/
def append (s : Series) (l : List Bool) : Series := ⟨s.marks ++ l⟩

theorem le_append (s : Series) (l : List Bool) : s ≤ append s l := List.prefix_append _ _

/-- Two series are compatible exactly when one extends the other (p. 363). -/
theorem compatible_iff {s t : Series} : Compatible s t ↔ s ≤ t ∨ t ≤ s := by
  constructor
  · rintro ⟨r, hs, ht⟩
    rcases le_total s.marks.length t.marks.length with h | h
    · exact Or.inl (List.prefix_of_prefix_length_le hs ht h)
    · exact Or.inr (List.prefix_of_prefix_length_le ht hs h)
  · rintro (h | h)
    · exact ⟨t, h, le_rfl⟩
    · exact ⟨s, le_rfl, h⟩

theorem snoc_incompatible (s : Series) : ¬ Compatible (snoc s false) (snoc s true) := by
  rw [compatible_iff]
  rintro (h | h)
  · have := List.IsPrefix.eq_of_length h (by simp [snoc])
    simp [snoc] at this
  · have := List.IsPrefix.eq_of_length h (by simp [snoc])
    simp [snoc] at this

/-- Principle d holds: `<0,1>` is dominated by the incompatible `<0,1,0>` and
`<0,1,1>`, and likewise for every series (p. 364). -/
theorem choicePrinciple : ChoicePrinciple Series :=
  fun s => ⟨snoc s false, snoc s true, le_snoc s _, le_snoc s _, snoc_incompatible s⟩

/-! ### Badiou's examples of dominations (p. 371) -/

/-- "End in a 1" discerns a domination. -/
theorem endsInOne_isDomination :
    IsDomination {s : Series | s.marks.getLast? = some true} :=
  fun s _ => ⟨snoc s true, by simp [snoc], le_snoc s true⟩

/-- "Having at least `n` 1's" discerns a domination, for every `n`. -/
theorem atLeastOnes_isDomination (n : ℕ) :
    IsDomination {s : Series | n ≤ s.marks.count true} :=
  fun s _ => ⟨append s (List.replicate n true), by simp [append], le_append _ _⟩

/-- "Having at least `n` 0's" too. -/
theorem atLeastZeros_isDomination (n : ℕ) :
    IsDomination {s : Series | n ≤ s.marks.count false} :=
  fun s _ => ⟨append s (List.replicate n false), by simp [append], le_append _ _⟩

/-- "but not, note, with 'begin by a 1', which does not discern a domination —
see for yourself": confirmed, `<0>` has no extension beginning with 1. -/
theorem beginsWithOne_not_isDomination :
    ¬ IsDomination {s : Series | s.marks.head? = some true} := by
  intro h
  obtain ⟨⟨t⟩, ht, hle⟩ := h ⟨[false]⟩ (by simp)
  obtain ⟨u, rfl⟩ := hle
  simp at ht

/-! ### The discernible correct part "only 1's" (p. 367–368) -/

/-- The series with only the mark 1. -/
def onlyOnes : Set Series := {s | ∀ b ∈ s.marks, b = true}

theorem onlyOnes_eq_replicate {s : Series} (h : s ∈ onlyOnes) :
    s.marks = List.replicate s.marks.length true :=
  List.eq_replicate_iff.2 ⟨rfl, h⟩

/-- "It so happens that this subset is correct." -/
theorem onlyOnes_isCorrect : IsCorrect onlyOnes := by
  refine ⟨fun p q hp hqp b hb => hp b (List.IsPrefix.subset hqp hb), fun p hp q hq => ?_⟩
  rcases le_total p.marks.length q.marks.length with h | h
  · refine ⟨q, hq, ?_, le_rfl⟩
    rw [le_iff, onlyOnes_eq_replicate hp, onlyOnes_eq_replicate hq]
    exact ⟨List.replicate (q.marks.length - p.marks.length) true,
      by rw [← List.replicate_add]; congr 1; omega⟩
  · refine ⟨p, hp, le_rfl, ?_⟩
    rw [le_iff, onlyOnes_eq_replicate hp, onlyOnes_eq_replicate hq]
    exact ⟨List.replicate (p.marks.length - q.marks.length) true,
      by rw [← List.replicate_add]; congr 1; omega⟩

/-- "The series which negate the property 'only having 1's' ... form a
domination." -/
theorem onlyOnes_compl_isDomination : IsDomination onlyOnesᶜ :=
  onlyOnes_isCorrect.compl_isDomination choicePrinciple

/-! ### The generic real (Cohen) -/

/-- The series that disagree somewhere with an infinite sequence `f`. -/
def disagree (f : ℕ → Bool) : Set Series :=
  {s | ∃ i, ∃ h : i < s.marks.length, s.marks[i] ≠ f i}

/-- Disagreeing with a given sequence is always a domination. -/
theorem disagree_isDomination (f : ℕ → Bool) : IsDomination (disagree f) :=
  fun s _ => ⟨snoc s (!f s.marks.length),
    ⟨s.marks.length, by simp [snoc], by simp [snoc]⟩, le_snoc _ _⟩

open Classical in
/-- The infinite sequence read off a part `G` of the conditions. -/
noncomputable def realOf (G : Set Series) (n : ℕ) : Bool :=
  if h : ∃ s ∈ G, n < s.marks.length then h.choose.marks[n]'h.choose_spec.2
  else false

/-- In a correct part, any condition agrees with the sequence read off the part. -/
theorem realOf_eq {G : Set Series} (hG : IsCorrect G) {s : Series} (hs : s ∈ G) {n : ℕ}
    (hn : n < s.marks.length) : realOf G n = s.marks[n] := by
  have h : ∃ s ∈ G, n < s.marks.length := ⟨s, hs, hn⟩
  rw [realOf]
  split
  · rename_i h'
    obtain ⟨r, -, hsr, htr⟩ := hG.rd2 _ h'.choose_spec.1 s hs
    rw [List.IsPrefix.getElem hsr, List.IsPrefix.getElem htr]
  · exact absurd h ‹_›

/-- **The generic sequence is new.** If the situation contains, for an
infinite sequence `f`, the domination of series disagreeing with `f`, then the
sequence read off a generic part is not `f`. In a situation that discerns the
sequence `f` (and is closed under the operations defining `disagree f`), the
generic part therefore determines a sequence it does not contain. -/
theorem realOf_ne {𝓜 : Set (Set Series)} {G : Set Series} (hG : IsGeneric 𝓜 G)
    {f : ℕ → Bool} (hf : disagree f ∈ 𝓜) : realOf G ≠ f := by
  obtain ⟨s, ⟨i, hi, hne⟩, hs⟩ := hG.meets _ hf (disagree_isDomination f)
  intro h
  apply hne
  rw [← h, realOf_eq hG.toIsCorrect hs hi]

/-- For any denumerable family of infinite sequences, there is a generic part
whose sequence differs from all of them. -/
theorem exists_new_real (F : Set (ℕ → Bool)) (hF : F.Countable) :
    ∃ G : Set Series, ∀ f ∈ F, realOf G ≠ f := by
  obtain ⟨G, hG, -⟩ := exists_generic (hF.image disagree) (⊥ : Series)
  exact ⟨G, fun f hf => realOf_ne hG ⟨f, hf, rfl⟩⟩

end Series
end BeingAndEvent
