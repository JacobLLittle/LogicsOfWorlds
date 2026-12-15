import LogicsOfWorlds.BookI.Present

/-!
# The traces of the four truth procedures (Book I §8, pp. 72–77)

In the typology Badiou writes the evental trace of each truth procedure as a
formula (Table 1.1, p. 77):

* art: "what seemed to partake of the formless is grasped as form …
  `¬f ⇒ f`" (p. 73);
* science: "the trace of a scientific event is of the form `¬l(m) ⇒ l(m)`"
  (p. 75);
* love: the world is the disjunction "`m ⊥ f`: there is no relation between
  the sexes"; the trace is "'There exists `u` such that `m` and `f`
  participate in `u`'. Or, more formally, `(∃u)[u ≤ f and u ≤ m]`" (p. 73–74);
* politics: the trace fixes the errant superpower of the state,
  "`ε ⇒ (St(A) = α)`" (p. 72).

These are written with the signs of the Greater Logic (`⇒`, `¬`, `≤`, `⊥`), so
we can ask what they mean there. In every case the answer is the same as in
Book V (Finding 12): **read inside one world, each trace is either impossible
or empty; it only makes sense as a passage between two indexings**, and
then it is exactly Book V's existential absolutization of an inexistent.

* `art_trace_iff`: inside one world, `¬f ⇒ f` only says `¬f = µ`. In a
  classical world that is `f = M` (`art_trace_boolean`), and in a chain it
  holds for every `f` that exists at all (`art_trace_linear`), so the trace
  marks nothing new.
* `art_trace_change`: read across an event, with `¬f` evaluated before and
  `f` after, the trace of a formerly inexistent `f` says exactly that `f` now
  exists maximally, which is the trace of Book V (`art_trace_inex`).
* `love_lower_inexists`, `love_upper_incompatible`: if `m` and `f` are
  absolutely different (`Id(m, f) = µ`), then any `u` with `u < m` and
  `u < f` inexists; and if both exist, nothing lies above both. With degrees
  instead of elements, the lower reading forces `u = µ` and the upper reading
  is satisfied by `M`, trivially (`love_degrees`).
* `love_changes_disjunction`: across an event, a `u` that exists after the
  encounter and lies under both `m` and `f` makes them identical to at least
  its degree. The encounter abolishes the "no relation" it starts from.
* The text writes the amorous trace `(∃u)[u ≤ f and u ≤ m]` (p. 74), but
  Table 1.1 writes `(∃u)[m ≤ u and f ≤ u]` (p. 77). The two readings are the
  lower and upper bound readings above.

The political trace needs the theory of cardinal excess from *Being and
Event* (the state of a situation exceeds it by an undetermined amount). It is
read with forcing in `BookI/PoliticalTrace.lean`, where `ε ⇒ φ` turns out to be
the forcing relation `ε ⊩ φ`.
-/

namespace LogicsOfWorlds

namespace BookI

variable {T : Type*} [Order.Frame T]

/-! ## Art and science: `¬f ⇒ f` -/

/-- Inside one world, the artistic (or scientific) trace `¬f ⇒ f` holds iff
`¬f = µ`. -/
theorem art_trace_iff (f : T) : (fᶜ ⇨ f) = ⊤ ↔ fᶜ = ⊥ := by
  rw [himp_eq_top_iff]
  constructor
  · intro h
    rw [← inf_eq_left.mpr h, compl_inf_self]
  · intro h
    rw [h]
    exact bot_le

/-- In a classical (Boolean) world the trace says `f = M`: the formless was
form all along, maximally. -/
theorem art_trace_boolean {B : Type*} [CompleteBooleanAlgebra B] (f : B) :
    (fᶜ ⇨ f) = ⊤ ↔ f = ⊤ := by
  rw [art_trace_iff, compl_eq_bot]

/-- In a world whose transcendental is a chain, the trace holds of *every*
`f` that is not `µ`. So it cannot mark the passage from the formless to form. -/
theorem art_trace_linear {L : Type*} [CompleteLinearOrder L] {f : L} (hf : f ≠ ⊥) :
    (fᶜ ⇨ f) = ⊤ := by
  rw [BookV.compl_eq_bot_of_ne_bot hf, bot_himp]

/-- In the three-element chain the middle degree satisfies the trace without
being maximal. -/
theorem art_trace_chain3 : ((1 : Fin 3)ᶜ ⇨ 1) = ⊤ ∧ (1 : Fin 3) ≠ ⊤ :=
  ⟨art_trace_linear (by decide), by rw [Chain3.top_eq]; decide⟩

/-- **The artistic trace across an event.** Evaluate `¬f` in the world before
and `f` in the world after: the trace holds iff `f`'s new existence is at
least the reverse of its old one. -/
theorem art_trace_change {A : Type*} (C : BookV.Change T A) (x : A) :
    ((C.before.E x)ᶜ ⇨ C.after.E x) = ⊤ ↔ (C.before.E x)ᶜ ≤ C.after.E x :=
  himp_eq_top_iff

/-- For a formerly inexistent `x` (the formless, what "rebelled against the
letter"), the trace across the event says exactly that `x` now exists
maximally: this is Book V's "existential absolutization of the inexistent"
(p. 394). -/
theorem art_trace_inex {A : Type*} (C : BookV.Change T A) {x : A}
    (hx : C.before.E x = ⊥) : ((C.before.E x)ᶜ ⇨ C.after.E x) = ⊤ ↔ C.after.E x = ⊤ := by
  rw [art_trace_change, hx, compl_bot, top_le_iff]

/-- In particular, for the proper inexistent of an event's site, the artistic
trace is the event: a singularity satisfies the artistic trace for `Ø_A`
across the change iff it is an event. -/
theorem art_trace_isEvent {A : Type*} (C : BookV.Change T A)
    (hs : BookV.IsSingularity C.before C.site) :
    ((C.before.E C.inex)ᶜ ⇨ C.after.E C.inex) = ⊤ ↔ C.IsEvent := by
  rw [art_trace_inex C C.inex_before, BookV.Change.isEvent_iff]
  exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩

/-! ## Love: `m ⊥ f` and the encounter `u` -/

section Love

variable {A : Type*} (W : Appearing T A)

/-- With degrees: if `m ∩ f = µ`, a common lower bound is `µ`, and a common
upper bound always exists (`M`). Neither reading of the trace says anything. -/
theorem love_degrees {m f : T} (hmf : m ⊓ f = ⊥) :
    (∀ u, u ≤ m ∧ u ≤ f ↔ u = ⊥) ∧ (m ≤ ⊤ ∧ f ≤ ⊤) := by
  refine ⟨fun u => ⟨fun ⟨hm, hf⟩ => le_bot_iff.mp (hmf ▸ le_inf hm hf), ?_⟩, le_top, le_top⟩
  rintro rfl
  exact ⟨bot_le, bot_le⟩

/-- With elements, lower reading (p. 74): a `u` "in which `m` and `f`
participate", `u < m` and `u < f`, inexists when `m` and `f` are absolutely
different. -/
theorem love_lower_inexists {m f u : A} (hmf : W.Id m f = ⊥) (hum : W.Le u m)
    (huf : W.Le u f) : W.E u = ⊥ := by
  apply le_bot_iff.mp
  calc W.E u = W.Id m u ⊓ W.Id u f := by
        rw [W.symm m u, ← hum, ← huf, inf_idem]
    _ ≤ W.Id m f := W.trans m u f
    _ = ⊥ := hmf

/-- With elements, upper reading (Table 1.1, p. 77): if `m < u` and `f < u`
then `m` and `f` are compatible (P.5), so `Em ∩ Ef ≤ Id(m, f) = µ`. If both
sexes exist, there is no such `u`. -/
theorem love_upper_incompatible {m f u : A} (hmf : W.Id m f = ⊥) (hmu : W.Le m u)
    (hfu : W.Le f u) : W.E m ⊓ W.E f = ⊥ :=
  le_bot_iff.mp (hmf ▸ (W.P3 m f).mp (W.P5 hmu hfu))

/-- **The encounter changes the disjunction.** After the event, an existing
`u` lying under both `m` and `f` makes them identical to at least the degree
of `u`. So the "absolute Two" `Id(m, f) = µ` of the world before cannot
survive the encounter. -/
theorem love_changes_disjunction {m f u : A} (hum : W.Le u m) (huf : W.Le u f) :
    W.E u ≤ W.Id m f := by
  calc W.E u = W.Id m u ⊓ W.Id u f := by
        rw [W.symm m u, ← hum, ← huf, inf_idem]
    _ ≤ W.Id m f := W.trans m u f

/-- Across an event: if `m ⊥ f` before and the encounter `u` exists after with
`u < m`, `u < f`, then `m` and `f` are no longer absolutely different. -/
theorem love_event {m f u : A} (C : BookV.Change T A) (hbefore : C.before.Id m f = ⊥)
    (hu : C.after.E u ≠ ⊥) (hum : C.after.Le u m) (huf : C.after.Le u f) :
    C.after.Id m f ≠ ⊥ ∧ C.before.Id m f = ⊥ :=
  ⟨fun h => hu (le_bot_iff.mp (h ▸ love_changes_disjunction C.after hum huf)), hbefore⟩

end Love

end BookI

end LogicsOfWorlds
