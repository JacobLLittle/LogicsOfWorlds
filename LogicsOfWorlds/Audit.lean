import LogicsOfWorlds.Worlds
import LogicsOfWorlds.Body
import LogicsOfWorlds.BookV.Event
import LogicsOfWorlds.BookVI.Points

/-!
# Fidelity audit: alternative readings, checked

Companion to `paper/notes/audit.md`. Each section takes a finding whose
verdict depends on how a word of Badiou's is read, formalizes the reading
Badiou's own text supports best, and records what survives.

1. **"Inaccessible" (Finding 7).** Badiou defines the word himself
   (dictionary, entry "Cardinal, inaccessible", p. 581): an infinite cardinal
   that "cannot be obtained, on the basis of a smaller cardinal", by union or
   power set, and he adds that `ℵ₀` "is nevertheless inaccessible". That is
   an infinite *strong limit* cardinal, not the standard notion (which is
   uncountable and regular). Under his definition the `V_(ω+ω)` counterexample
   fails: its cardinality is Badiou-inaccessible
   (`vonNeumann_badiouInaccessible`).
2. **Formula 8 and the organ (Findings 17, 18) in a genuine event.** Book VII
   assumes the object "is a site, and more particularly an event" (p. 484).
   `BodyEvent.C` is a Book V event (two indexings) whose before-state obeys
   even the *strict* postulate and whose after-state is the object of the
   formula 8 counterexample, with `ε` the former proper inexistent.
3. **"A surjective homomorphism conserves the reverse" (Finding 20).** The
   only instance Badiou uses, `φ(¬µ) = ¬φ(µ)`, holds in every world
   (`Point.map_compl_bot`), and so does half of the general claim
   (`Point.compl_imp_not`). Only the converse half fails.
4. **Badiou's note on the Kronecker object** (pp. 546–547): both the
   objection and Badiou's reply check out (`Kronecker`).
-/

namespace LogicsOfWorlds

namespace Audit

open Cardinal Ordinal ZFSet Order

/-! ## 1. Badiou's own definition of "inaccessible" -/

/-- **Badiou-inaccessible** (dictionary, p. 581): infinite, and no smaller
cardinal reaches it by taking power sets. (Union of a smaller cardinal is
never larger than it.) -/
def IsBadiouInaccessible (κ : Cardinal) : Prop := ℵ₀ ≤ κ ∧ IsStrongLimit κ

/-- "The infinite cardinal `ℵ₀` … is nevertheless inaccessible" (p. 581). -/
theorem aleph0_badiouInaccessible : IsBadiouInaccessible ℵ₀ :=
  ⟨le_rfl, isStrongLimit_aleph0⟩

/-- Every standard inaccessible is Badiou-inaccessible, not conversely
(`ℵ₀`). -/
theorem IsInaccessible.badiou {κ : Cardinal} (h : IsInaccessible κ) :
    IsBadiouInaccessible κ :=
  ⟨h.aleph0_lt.le, h.isStrongLimit⟩

/-- The cardinality of `V_o`, at a limit `o ≥ ω`, is Badiou-inaccessible. -/
theorem vonNeumann_badiouInaccessible {o : Ordinal.{u}} (ho : IsSuccLimit o)
    (hω : ω ≤ o) : IsBadiouInaccessible (card (V_ o)) := by
  rw [card_vonNeumann]
  refine ⟨?_, isStrongLimit_preBeth.mpr ho⟩
  rw [← preBeth_omega]
  exact preBeth_mono hω

/-- **Finding 7 does not survive Badiou's own definition**: the closed world
`V_(ω+ω)` has a Badiou-inaccessible cardinality, though not a standard
inaccessible one (`not_inaccessible_vonNeumann`). -/
theorem omega_omega_badiouInaccessible :
    IsBadiouInaccessible (card (V_ (ω + ω : Ordinal.{u}))) :=
  vonNeumann_badiouInaccessible (isSuccLimit_add _ isSuccLimit_omega0)
    (by simp)

/-- What Badiou's demonstration (pp. 333–334) proves is the element-level
version, and this holds in every closed world: no element, nor its power
set, nor its union, reaches the cardinality of the world. -/
theorem closedWorld_element_bounds {m : ZFSet.{u}} (hm : IsClosedWorld m) {A : ZFSet.{u}}
    (hA : A ∈ m) :
    card A < card m ∧ 2 ^ card A < card m ∧ card (⋃₀ A) < card m :=
  ⟨hm.card_lt_of_mem hA, hm.two_pow_card_lt hA, hm.card_lt_of_mem (hm.sUnion_mem A hA)⟩

/-! ## 2. The formula 8 counterexample comes from a genuine event -/

namespace BodyEvent

open BookV

/-- Before: `0` (the future trace `ε`) is the unique proper inexistent, the
site `1` and the element `2` exist maximally and are pairwise distinct.
After: the object of `Counterexample.W`, in which `ε = 0` and the site `1`
exist maximally and are absolutely identical, and `2` inexists. -/
def C : Change Prop (Fin 3) where
  before := BookV.Discrete.obj (· ≠ 0)
  after := Counterexample.W
  site := 1
  inex := 0
  inex_before := (BookV.Discrete.isInexistent_iff _ _).mpr (by decide)

/-- It is an event in Book V's sense: the site is a singularity and
`EA ⇒ EØA = M`. -/
theorem isEvent : C.IsEvent := by
  rw [Change.isEvent_iff]
  refine ⟨?_, ?_⟩
  · change (BookV.Discrete.obj (· ≠ (0 : Fin 3))).E 1 = ⊤
    rw [BookV.Discrete.E_obj]
    exact eq_true (by decide)
  · change Counterexample.W.E 0 = ⊤
    simp [Appearing.E, Counterexample.W]

/-- The before-state obeys the **strict** postulate: `0` is its only
inexistent. -/
theorem before_strict : C.before.StrictMaterialist :=
  BookV.Discrete.strict _ 0 (by simp) fun y hy => by simpa using hy

/-- The after-state obeys the postulate of materialism. -/
theorem after_materialist : C.after.Materialist := Counterexample.materialist

/-- `ε` is the former proper inexistent, now existing maximally. -/
theorem trace : IsInexistent C.before C.inex ∧ C.after.E C.inex = ⊤ :=
  ⟨C.inex_before, isEvent.absolutizes⟩

/-- **Formula 8 fails in this post-evental object**: the site `1` belongs to
the body of `ε`, differs from `ε`, and exists maximally. -/
theorem formula8_false_after_event :
    C.after.E C.inex = ⊤ ∧ (1 : Fin 3) ∈ C.after.body C.inex ∧ (1 : Fin 3) ≠ C.inex ∧
      C.after.E 1 = ⊤ :=
  BodyCounterexample.formula8_false

end BodyEvent

/-! ## 3. Conservation of the reverse by points -/

namespace Point

open BookVI

variable {T : Type*} [Order.Frame T] (x : BookVI.Point T)

/-- The instance Badiou uses (p. 440): `φ(¬µ) = ¬φ(µ)`, i.e. `φ(M) = 1`. -/
theorem map_compl_bot : x.φ (⊥ : T)ᶜ ↔ ¬ x.φ ⊥ := by
  rw [compl_bot]
  exact ⟨fun _ => x.not_bot, fun _ => x.top⟩

/-- Half of conservation holds in every world: `φ(¬p) = 1` forces
`φ(p) = 0`. (The other half fails: `Chain3.reverse_not_conserved`.) -/
theorem compl_imp_not {p : T} (h : x.φ pᶜ) : ¬ x.φ p := fun hp => x.not_compl hp h

end Point

/-! ## 4. Badiou's own repair of the postulate in ontology (note, pp. 546–547)

Guillaume's objection: the Kronecker indexing of a pure set `A` (identity is
equality, over `{0, 1}`) does not satisfy the postulate of materialism,
because nothing prescribes the null atom. Badiou's reply: objectivate `A` as
its "canonical classical exposition" `A* = {∅} ∪ {{x} | x ∈ A}`, with
`Id(x, y) = 1` iff `x` and `y` share an element. We model `A*` as
`Option A` (`none` is `∅`, `some x` is `{x}`). -/

namespace Kronecker

/-- The objection is correct: the Kronecker indexing is never materialist. -/
theorem kronecker_not_materialist (A : Type*) :
    ¬ (BookV.Discrete.obj (fun _ : A => True)).Materialist := fun hM => by
  obtain ⟨z, hz⟩ := (BookV.Discrete.obj (fun _ : A => True)).exists_inexistent hM
  have h : (True : Prop) = ⊥ := by rw [← BookV.Discrete.E_obj (fun _ : A => True) z]; exact hz
  exact (h ▸ trivial : (⊥ : Prop))

/-- Badiou's reply is correct, even on the strict reading: `A*` obeys the
strict postulate, with `∅` as its unique proper inexistent. -/
theorem star_strict (A : Type*) :
    (BookV.Discrete.obj (fun o : Option A => o.isSome)).StrictMaterialist :=
  BookV.Discrete.strict _ none (by simp) fun y hy => by
    cases y with
    | none => rfl
    | some _ => simp at hy

end Kronecker

end Audit

end LogicsOfWorlds
