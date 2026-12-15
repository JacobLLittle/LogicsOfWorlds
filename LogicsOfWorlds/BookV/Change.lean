import LogicsOfWorlds.Object

/-!
# Book V: The four forms of change, inside one world (LoW pp. 357–396)

Formal sources: Section 1 §§3–6 (pp. 369–379) and Section 3, "Formalizing
the upsurge?" (pp. 389–396), including the *Table of the forms of change*
(p. 395).

Badiou classifies change in an object `(A, Id)` of a world by three
criteria (p. 394):

1. **ontological**: is `A` a *site*, i.e. does `A ∈ A` happen?
2. **existential**: what is the existence `EA` of the site?
   `EA ≠ M` makes it a *fact*, `EA = M` a *singularity*.
3. **consequential**: does the site *really affect* the proper inexistent
   `ØA`, i.e. is `(EA ⇒ EØA) = M`? If so, the singularity is *strong*
   (an *event*); otherwise it is *weak*.

This file formalizes the logical vocabulary (dependence `⇒`, consequence,
real affection) and checks every entry of the table inside a single
transcendental. The site's self-belonging cannot be expressed in Lean's
type theory (see `BookV/Site.lean`), so here a site is represented by a
designated element `s : A` that plays the role of `A` among its own
elements.

The main result is `no_strong_singularity`: inside one world, a strong
singularity forces `M = µ`. Badiou says as much ("the equation is also
formally impossible", p. 393). The consistent reading, in which the event is
a passage between two indexings of `A`, is in `BookV/Event.lean`.
-/

namespace LogicsOfWorlds

namespace BookV

variable {T : Type*} [Order.Frame T]

/-! ## Dependence (Book II §3, recalled p. 369) -/

/-- **Dependence** (p. 369): "the dependence of a degree `q` with regard to a
degree `p` is the envelope of all the degrees `t` whose conjunction with `p`
remains lesser than or equal to `q`". This is Mathlib's Heyting implication
`p ⇨ q`, so we may use `⇨` for Badiou's `p ⇒ q`. -/
theorem dependence_eq_envelope (p q : T) : p ⇨ q = sSup {t | p ⊓ t ≤ q} := by
  rw [himp_eq_sSup]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, inf_comm]

/-- "Under these regular conditions we have `(p ⇒ q) = M` if and only if
`p ≤ q`" (p. 392). -/
theorem dependence_eq_top_iff (p q : T) : (p ⇨ q) = ⊤ ↔ p ≤ q := himp_eq_top_iff

/-- The reverse is dependence on the minimum: `p ⇒ µ = ¬p`
(footnote * to the table, p. 395). -/
theorem dependence_bot (p : T) : (p ⇨ ⊥) = pᶜ := himp_bot p

/-- `M ⇒ µ = ¬M = µ` (footnote ** to the table, p. 395). -/
theorem top_dependence_bot : ((⊤ : T) ⇨ ⊥) = ⊥ := by
  rw [himp_bot, compl_top]

variable {A : Type*} (W : Appearing T A)

/-! ## Consequence and real affection between elements -/

/-- **Consequence** (p. 370): "`b` is the consequence of `a` to the exact
extent of the value of the entailment of `q` by `p`", where `Ea = p` and
`Eb = q`. -/
def conseq (a b : A) : T := W.E a ⇨ W.E b

/-- **Real affection** (p. 392): "`x` really affects `y` ↔ `(Ex ⇒ Ey) = M`". -/
def ReallyAffects (x y : A) : Prop := conseq W x y = ⊤

/-- Real affection is the order of existence. -/
theorem reallyAffects_iff (x y : A) : ReallyAffects W x y ↔ W.E x ≤ W.E y :=
  himp_eq_top_iff

/-- Every element really affects itself. -/
theorem reallyAffects_refl (x : A) : ReallyAffects W x x :=
  (reallyAffects_iff W x x).mpr le_rfl

/-- Real affection is transitive: a consequence of a consequence is a
consequence. -/
theorem reallyAffects_trans {x y z : A} (hxy : ReallyAffects W x y)
    (hyz : ReallyAffects W y z) : ReallyAffects W x z := by
  rw [reallyAffects_iff] at *
  exact hxy.trans hyz

/-! ## Modification (p. 390) -/

/-- **Modification** (p. 390): "it is enough to know that for `x ∈ A` and
`y ∈ A`, `Id(x, y) ≠ M`, to corroborate that the pair `{x, y}` registers a
modification in the appearing of `A`". -/
def RegistersModification (x y : A) : Prop := W.Id x y ≠ ⊤

/-- "Modification = objectivation" (p. 391): as soon as one element does not
exist maximally, every pair containing it registers a modification. So every
object that is not uniformly maximal is already a field of modifications. -/
theorem registersModification_of_E_ne_top {x : A} (hx : W.E x ≠ ⊤) (y : A) :
    RegistersModification W x y :=
  fun h => hx (top_le_iff.mp (h ▸ W.Id_le_E_left x y))

/-! ## The proper inexistent (Book IV §4, used throughout Book V) -/

/-- An element is a **proper inexistent** if its existence is minimal,
`EØA = µ` (p. 322; p. 341–342). -/
def IsInexistent (o : A) : Prop := W.E o = ⊥

/-- An inexistent is absolutely different from everything:
`Id(ØA, x) = µ` (p. 342, via P.1). -/
theorem Id_inexistent {o : A} (ho : IsInexistent W o) (x : A) : W.Id o x = ⊥ :=
  le_bot_iff.mp (ho ▸ W.Id_le_E_left o x)

/-- Under the postulate of materialism every object has a proper inexistent
(p. 341–342): the constant atom `µ` must be real. -/
theorem exists_inexistent (hM : W.Materialist) : ∃ o, IsInexistent W o := by
  obtain ⟨o, ho⟩ := hM (fun _ => (⊥ : T))
    ⟨fun _ _ => inf_le_left, fun _ _ => by simp⟩
  refine ⟨o, ?_⟩
  have := congrFun ho o
  exact this.symm

/-- Uniqueness of the proper inexistent (p. 323, p. 342), in the form in
which it holds: any two inexistents prescribe the same atom ("our element
`a` and `ØA` are transcendentally identical"). They need not be equal as
elements; see `BookV.Event.Counterexample`. -/
theorem inexistent_unique {o o' : A} (ho : IsInexistent W o) (ho' : IsInexistent W o') :
    W.atomOf o = W.atomOf o' := by
  funext x
  simp only [Appearing.atomOf, Id_inexistent W ho, Id_inexistent W ho']

/-! ## The typology of change (pp. 391–394) -/

/-- A site is a **fact** if `EA = p` with `p ≠ M` (p. 392). -/
def IsFact (s : A) : Prop := W.E s ≠ ⊤

/-- A site is a **singularity** if `EA = M` (p. 392). -/
def IsSingularity (s : A) : Prop := W.E s = ⊤

/-- The site `s` **sublates** the inexistent `o`: `(EA ⇒ EØA) = M`
(p. 393). -/
def Sublates (s o : A) : Prop := ReallyAffects W s o

/-- **Strong singularity, or event** (p. 394): "a singularity, that is
`EA = M`, which really affects the proper inexistent of the object, that is
`(EA ⇒ EØA) = M`". -/
def IsStrongSingularity (s o : A) : Prop :=
  IsSingularity W s ∧ IsInexistent W o ∧ Sublates W s o

/-- The third column of the table, in general: the value of `EA ⇒ EØA` is
always the reverse of the existence of the site. -/
theorem sublationValue_eq_compl {o : A} (ho : IsInexistent W o) (s : A) :
    conseq W s o = (W.E s)ᶜ := by
  rw [conseq, ho, himp_bot]

/-- **Table, row "fact"** (p. 395): `EA = p` gives `EA ⇒ EØA = ¬p`. -/
theorem table_fact {s o : A} {p : T} (hs : W.E s = p) (ho : IsInexistent W o) :
    conseq W s o = pᶜ := by
  rw [sublationValue_eq_compl W ho, hs]

/-- **Table, row "weak singularity"** (p. 395): `EA = M` gives
`EA ⇒ EØA = µ`. -/
theorem table_singularity {s o : A} (hs : IsSingularity W s) (ho : IsInexistent W o) :
    conseq W s o = ⊥ := by
  rw [sublationValue_eq_compl W ho, show W.E s = ⊤ from hs, compl_top]

/-- A fact "only really affects those beings whose intensity of existence is
superior to its own" (p. 392). -/
theorem fact_affects_iff {s : A} {p : T} (hs : W.E s = p) (x : A) :
    ReallyAffects W s x ↔ p ≤ W.E x := by
  rw [reallyAffects_iff, hs]

/-- "A singularity only affects the 'absolute' elements of the object"
(p. 393): `(EA ⇒ Ex) = M ↔ Ex = M`.

So, inside one world, *every* singularity satisfies the law that Badiou uses
to define a **weak** singularity ("a singularity that leaves unchanged the
logical law `(EA ⇒ Ex) = M` if and only if `Ex = M`", p. 393). -/
theorem singularity_affects_iff {s : A} (hs : IsSingularity W s) (x : A) :
    ReallyAffects W s x ↔ W.E x = ⊤ := by
  rw [reallyAffects_iff, show W.E s = ⊤ from hs, top_le_iff]

/-- The site sublates the inexistent iff the site itself inexists
(p. 393: "this means that `A` inexists"). -/
theorem sublates_iff {s o : A} (ho : IsInexistent W o) :
    Sublates W s o ↔ W.E s = ⊥ := by
  rw [Sublates, reallyAffects_iff, ho, le_bot_iff]

/-- **A fact does not sublate the inexistent** (p. 393), provided its
existence is not minimal.

**NOTE.** Badiou defines a fact by `EA = p, p ≠ M` (p. 392) and the table
writes `p < M`. Neither excludes `p = µ`, and a site with `EA = µ` *does*
satisfy `(EA ⇒ EØA) = M`, since `µ ⇒ µ = M`. Badiou excludes this case in
prose ("contrary to the hypothesis (existence of a site)", p. 393). The
definition of fact therefore needs `µ < p < M`. -/
theorem fact_not_sublates {s o : A} (ho : IsInexistent W o) (hs : W.E s ≠ ⊥) :
    ¬ Sublates W s o :=
  fun h => hs ((sublates_iff W ho).mp h)

/-- The degenerate case behind the NOTE above: a nil "fact" sublates. -/
theorem nil_site_sublates {s o : A} (ho : IsInexistent W o) (hs : W.E s = ⊥) :
    Sublates W s o :=
  (sublates_iff W ho).mpr hs

/-- **Inside one world there is no strong singularity** unless the
transcendental is trivial (`M = µ`). Badiou: "If `A` is a singularity—and
not just a fact—the equation is also formally impossible" (p. 393), and
"if `(EA ⇒ EØA) = M` … we therefore have `M ≤ EØA`, and finally `EØA = M`.
While what we had, by virtue of the definition of the inexistent, was
`EØA = µ`" (p. 394). -/
theorem no_strong_singularity {s o : A} (h : IsStrongSingularity W s o) :
    (⊤ : T) = ⊥ := by
  obtain ⟨hs, ho, hsub⟩ := h
  rw [sublates_iff W ho] at hsub
  exact (show W.E s = ⊤ from hs).symm.trans hsub

/-- The same, for a nontrivial transcendental. -/
theorem not_isStrongSingularity [Nontrivial T] (s o : A) :
    ¬ IsStrongSingularity W s o :=
  fun h => top_ne_bot (α := T) (no_strong_singularity W h)

/-! ## Facts and singularities in a non-Boolean transcendental -/

/-- In a linearly ordered transcendental (a chain of degrees, such as
`[0, 1]`), every nonzero degree has reverse `µ`. So for a fact with
`µ < p < M` the table's value `EA ⇒ EØA = ¬p` is `µ`, the same value as for
a weak singularity: the third column separates facts from singularities only
in a Boolean transcendental. The classification rests entirely on `EA`. -/
theorem compl_eq_bot_of_ne_bot {L : Type*} [CompleteLinearOrder L] {p : L} (hp : p ≠ ⊥) :
    pᶜ = ⊥ := by
  rcases le_total pᶜ p with h | h
  · rw [← inf_eq_left.mpr h, compl_inf_self]
  · exact absurd (by rw [← inf_eq_left.mpr h, inf_compl_self]) hp

theorem table_fact_linear {L : Type*} [CompleteLinearOrder L] {A : Type*}
    (W : Appearing L A) {s o : A} (hs : W.E s ≠ ⊥) (ho : IsInexistent W o) :
    conseq W s o = ⊥ := by
  rw [sublationValue_eq_compl W ho, compl_eq_bot_of_ne_bot hs]

end BookV

end LogicsOfWorlds
