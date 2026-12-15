import Mathlib.Order.Basic
import Mathlib.Data.List.Basic

/-!
# Book I: the mathemes of the subject, as syntax (LoW pp. 43–78)

Book I presents the subject as "a system of forms and operations" (p. 47)
written with three letters and five operations:

* letters: the evental trace `ε`, the body `C`, the present `π`;
* operations (p. 62, p. 570 Statement 7): the bar of subordination `—`,
  erasure `/`, consequence `⇒`, negation `¬` and extinction `=`.

The erased body `¢` is `C` under erasure, and the extinguished present `π̶`
is `π` under extinction. A bar is written as a fraction: what is above the
bar *dominates*, what is below is *subordinated* to it.

Badiou says these formulas are "sui generis" and calls them mathemes
"borrowing Lacan's term" (p. 389): Book I is "devoid of a para-mathematical
apparatus" (p. 390). So this file treats them first as what they are on the
page, terms of a small formal language, and checks the structural claims
Badiou makes about them. The semantic question (what the mathemes mean in
the Greater Logic) is in `BookI/Semantics.lean`.

The three mathemes (p. 53, p. 56, p. 60; Statement 9, p. 570):

```
faithful:   ε          reactive:  ¬ε                obscure:  C ⇒ (¬ε ⇒ ¬¢)
            ─ ⇒ π                 ─────────── ⇒ π̶             ────────────
            ¢                     ε                                π
                                  ─ ⇒ π
                                  ¢
```
-/

namespace LogicsOfWorlds

namespace BookI

/-- The three letters of the formal theory of the subject (p. 49, p. 62). -/
inductive Letter
  | trace    -- `ε`, the trace of the event
  | body     -- `C`, the body
  | present  -- `π`, the present
  deriving DecidableEq, Repr

/-- The five operations (p. 62; Statement 7, p. 570).

**NOTE.** On p. 49 the translation reads "There are four operations: the bar,
the consequence (or implication), erasure (the diagonal bar) and negation.
The appearance of a fifth, negation, is a matter of effects more than of
acts." Negation is named twice. Every other list (p. 62, p. 71, p. 453,
Statement 7 on p. 570) has five distinct operations, the fifth being
extinction, so we follow those. -/
inductive Op
  | bar | erase | imp | neg | extinct
  deriving DecidableEq, Repr

/-- Subjective formulas. `bar num den` is `num` written over `den`: `den` is
subordinated to `num`. -/
inductive Matheme
  | letter : Letter → Matheme
  | bar : Matheme → Matheme → Matheme
  | imp : Matheme → Matheme → Matheme
  | neg : Matheme → Matheme
  | erase : Matheme → Matheme
  | extinct : Matheme → Matheme
  deriving DecidableEq, Repr

namespace Matheme

/-- `ε`. -/
def ε : Matheme := letter .trace
/-- `C`, the body without erasure: in the obscure matheme, the "full body"
(City, God, Race, p. 60). -/
def C : Matheme := letter .body
/-- `π`. -/
def π : Matheme := letter .present
/-- `¢`, the body under erasure: "under its subjectivated form, the body is
therefore inscribed as `¢`" (p. 53). -/
def slashC : Matheme := erase C
/-- `π̶`, "the double bar of extinction" on the present (p. 55–56). -/
def πExt : Matheme := extinct π

/-- **The matheme of the faithful subject** (p. 53). -/
def faithful : Matheme := imp (bar ε slashC) π

/-- **The matheme of the reactive subject** (p. 56): "when the law of the
negation of any trace of the event imposes itself, the form of the faithful
subject passes under the bar, and the production of the present exposes its
deletion." -/
def reactive : Matheme := imp (bar (neg ε) faithful) πExt

/-- **The matheme of the obscure subject** (p. 60). -/
def obscure : Matheme := bar (imp C (imp (neg ε) (neg slashC))) π

/-- Furet's formula, a partial form of reaction (p. 57): "He pretends that
the present `π` can be obtained without `ε`." -/
def furet : Matheme := imp (neg ε) π

/-- Furet's "underlying schema" (p. 57), with the extinguished present. -/
def furet' : Matheme := imp (neg ε) πExt

/-! ## Subformulas, letters, operations -/

/-- All subformulas, the formula itself included. -/
def subterms : Matheme → List Matheme
  | m@(letter _) => [m]
  | m@(bar a b) => m :: (subterms a ++ subterms b)
  | m@(imp a b) => m :: (subterms a ++ subterms b)
  | m@(neg a) => m :: subterms a
  | m@(erase a) => m :: subterms a
  | m@(extinct a) => m :: subterms a

/-- The letters a formula is made of. -/
def letters : Matheme → List Letter
  | letter l => [l]
  | bar a b => letters a ++ letters b
  | imp a b => letters a ++ letters b
  | neg a => letters a
  | erase a => letters a
  | extinct a => letters a

/-- The operations a formula uses. -/
def ops : Matheme → List Op
  | letter _ => []
  | bar a b => .bar :: (ops a ++ ops b)
  | imp a b => .imp :: (ops a ++ ops b)
  | neg a => .neg :: ops a
  | erase a => .erase :: ops a
  | extinct a => .extinct :: ops a

/-- All five operations. -/
def allOps : List Op := [.bar, .erase, .imp, .neg, .extinct]

theorem mem_allOps (o : Op) : o ∈ allOps := by cases o <;> decide

/-- All three letters. -/
def allLetters : List Letter := [.trace, .body, .present]

theorem mem_allLetters (l : Letter) : l ∈ allLetters := by cases l <;> decide

/-- The three figures together use all five operations, and each of the
three figures uses only some of them. Extinction is used by the reactive
subject alone; negation is absent from the faithful subject ("an operator of
negation, of which we have yet to make use", p. 55). -/
theorem ops_faithful (o : Op) : o ∈ ops faithful ↔ o ∈ [Op.bar, .erase, .imp] := by
  have : ∀ o ∈ allOps, (o ∈ ops faithful ↔ o ∈ [Op.bar, .erase, .imp]) := by decide
  exact this o (mem_allOps o)
theorem ops_reactive (o : Op) : o ∈ ops reactive ↔ o ∈ allOps := by
  have : ∀ o ∈ allOps, (o ∈ ops reactive ↔ o ∈ allOps) := by decide
  exact this o (mem_allOps o)
theorem ops_obscure (o : Op) : o ∈ ops obscure ↔ o ∈ [Op.bar, .erase, .imp, .neg] := by
  have : ∀ o ∈ allOps, (o ∈ ops obscure ↔ o ∈ [Op.bar, .erase, .imp, .neg]) := by decide
  exact this o (mem_allOps o)

/-- "They are so many formal arrangements of the letters `ε`, `C` and `π`"
(p. 62): each matheme uses all three letters. -/
theorem letters_complete (l : Letter) :
    l ∈ letters faithful ∧ l ∈ letters reactive ∧ l ∈ letters obscure := by
  have : ∀ l ∈ allLetters,
      l ∈ letters faithful ∧ l ∈ letters reactive ∧ l ∈ letters obscure := by decide
  exact this l (mem_allLetters l)

/-! ## Bar depth: what lies under how many bars

We read a fraction `num / den` as putting `den` one bar lower than `num`.
`depths s m` lists, for each occurrence of `s` in `m`, how many bars lie
above it. We do not look inside an extinction: the `π` in `π̶` is not an
occurrence of the present, but part of the extinguished present, which is a
different item ("the difference between the active present (`π`) and the
extinguished present", p. 58). -/

/-- Bar depths of the occurrences of `s` in `m`. -/
def depths (s : Matheme) : Matheme → List ℕ
  | m@(letter _) => if m = s then [0] else []
  | m@(bar a b) =>
      (if m = s then [0] else []) ++ depths s a ++ (depths s b).map (· + 1)
  | m@(imp a b) => (if m = s then [0] else []) ++ depths s a ++ depths s b
  | m@(neg a) => (if m = s then [0] else []) ++ depths s a
  | m@(erase a) => (if m = s then [0] else []) ++ depths s a
  | m@(extinct _) => if m = s then [0] else []

/-- "The body is held at the furthest distance from the (negative)
declaration that founds the reactive subject. In effect, it is held under a
double bar" (p. 56). In the faithful matheme it is under one bar. -/
theorem body_double_bar : depths slashC reactive = [2] ∧ depths slashC faithful = [1] := by decide

/-- The obscure subject does not put the body under a bar: it negates it
openly, "of a military or police-like kind for `¢`" (p. 60). -/
theorem obscure_body_unbarred :
    depths slashC obscure = [0] ∧ depths (neg slashC) obscure = [0] := by
  decide

/-- "It is the present itself that falls under the bar" (p. 59). -/
theorem obscure_present_barred : depths π obscure = [1] := by decide

/-! ## Dominant instance and unconscious

Badiou reads every matheme through its principal bar: what is over the bar
is the *dominant instance*, what is under it the *unconscious*. We take the
principal bar to be the first bar met when reading the formula from the top,
not entering any bar. -/

/-- The principal bar of a formula, as the pair (dominant, unconscious). -/
def principal : Matheme → Option (Matheme × Matheme)
  | letter _ => none
  | bar a b => some (a, b)
  | imp a b => (principal a).orElse fun _ => principal b
  | neg a => principal a
  | erase a => principal a
  | extinct a => principal a

/-- What is over the principal bar. -/
def dominant (m : Matheme) : Option Matheme := (principal m).map Prod.fst

/-- What is under the principal bar. -/
def unconscious (m : Matheme) : Option Matheme := (principal m).map Prod.snd

/-- Faithful: "a divided (and new) body becomes, under the bar, something like
the active unconscious of a trace of the event" (p. 53). -/
theorem faithful_unconscious : dominant faithful = some ε ∧ unconscious faithful = some slashC := by
  decide

/-- Reactive: "it is really the 'no to the event', as the negation of its
trace, which is the dominant instance (over the bar)" (p. 55); "the form of
the faithful subject nonetheless remains the unconscious of the reactive
subject. It is this form which is under the bar" (p. 56). -/
theorem reactive_unconscious :
    dominant reactive = some (neg ε) ∧ unconscious reactive = some faithful := by decide

/-- Obscure: "it is the present which is directly its unconscious" (p. 61).
What dominates is the full body's statement `C ⇒ (¬ε ⇒ ¬¢)`. -/
theorem obscure_unconscious :
    dominant obscure = some (imp C (imp (neg ε) (neg slashC))) ∧ unconscious obscure = some π := by
  decide

/-! ## The order production → denial → occultation (p. 62–63)

"The denial of the present supposes its production, and its occultation
supposes a formula of denial. … Formally, in order to have `¬ε`, one needs
`ε`; to have `π̶`, it is useful to have `π`; to inscribe `C ⇒ (¬ε ⇒ ¬¢)`,
one requires `¢`, and so on." -/

/-- Reaction contains the whole faithful form, as a subformula. -/
theorem faithful_mem_reactive : faithful ∈ subterms reactive := by decide

/-- Occultation contains the reactive subject's own operator, the negation of
the trace, which the faithful subject does not have. -/
theorem negTrace_mem : neg ε ∈ subterms reactive ∧ neg ε ∈ subterms obscure ∧
    neg ε ∉ subterms faithful := by decide

/-- But occultation does **not** contain the faithful form, nor the reactive
form, although it has all their letters. This is Badiou's contrast between
reaction, which "conserves the form of the faithful subject as its
articulated unconscious", and the obscure subject, which "de-articulates in
appearing the formal data of fidelity" (p. 61). -/
theorem obscure_dearticulates :
    faithful ∉ subterms obscure ∧ reactive ∉ subterms obscure ∧
      bar ε slashC ∉ subterms obscure ∧
      (∀ l ∈ allLetters, l ∈ letters faithful → l ∈ letters obscure) ∧
      ε ∈ subterms obscure ∧ slashC ∈ subterms obscure ∧ π ∈ subterms obscure := by
  decide

/-- Every formula is among its own subformulas. -/
theorem self_mem_subterms (s : Matheme) : s ∈ subterms s := by cases s <;> simp [subterms]

/-- Each decorated letter needs its undecorated form (p. 63). -/
theorem decorations_presuppose (m s : Matheme) (h : neg s ∈ subterms m ∨ extinct s ∈ subterms m ∨
    erase s ∈ subterms m) : s ∈ subterms m := by
  have key : ∀ m t : Matheme, t ∈ subterms m → ∀ s ∈ subterms t, s ∈ subterms m := by
    intro m
    induction m with
    | letter l =>
        intro t ht s hs
        simp only [subterms, List.mem_singleton] at ht
        subst ht
        exact hs
    | bar a b iha ihb =>
        intro t ht s hs
        simp only [subterms, List.mem_cons, List.mem_append] at ht ⊢
        rcases ht with rfl | ht | ht
        · simpa [subterms] using hs
        · exact Or.inr (Or.inl (iha t ht s hs))
        · exact Or.inr (Or.inr (ihb t ht s hs))
    | imp a b iha ihb =>
        intro t ht s hs
        simp only [subterms, List.mem_cons, List.mem_append] at ht ⊢
        rcases ht with rfl | ht | ht
        · simpa [subterms] using hs
        · exact Or.inr (Or.inl (iha t ht s hs))
        · exact Or.inr (Or.inr (ihb t ht s hs))
    | neg a iha =>
        intro t ht s hs
        simp only [subterms, List.mem_cons] at ht ⊢
        rcases ht with rfl | ht
        · simpa [subterms] using hs
        · exact Or.inr (iha t ht s hs)
    | erase a iha =>
        intro t ht s hs
        simp only [subterms, List.mem_cons] at ht ⊢
        rcases ht with rfl | ht
        · simpa [subterms] using hs
        · exact Or.inr (iha t ht s hs)
    | extinct a iha =>
        intro t ht s hs
        simp only [subterms, List.mem_cons] at ht ⊢
        rcases ht with rfl | ht
        · simpa [subterms] using hs
        · exact Or.inr (iha t ht s hs)
  rcases h with h | h | h <;> exact key m _ h s (by simp [subterms, self_mem_subterms])

/-! ## Destinations, read off the position of the present

"We have seen how the effective concern of a figure of the subject is the
present as such. The faithful subject organizes its production, the reactive
subject its denial (in the guise of its deletion) and the obscure subject its
occultation (the passage under the bar)" (p. 62). This can be read off where
`π` and `π̶` sit. -/

/-- The three destinations that belong to a single figure (resurrection is
"supernumerary", p. 62, and involves two worlds). -/
inductive Destination
  | production | denial | occultation
  deriving DecidableEq, Repr

/-- Production: the present is produced at the top level. Denial: what is
produced at the top level is the extinguished present, and the real present
is under a bar. Occultation: the present appears only under a bar, and no
extinguished present is produced. -/
def destination (m : Matheme) : Option Destination :=
  if 0 ∈ depths π m then some .production
  else if 0 ∈ depths πExt m ∧ (depths π m).any (· > 0) then some .denial
  else if (depths π m).any (· > 0) ∧ depths πExt m = [] then some .occultation
  else none

/-- Each figure has the destination Badiou assigns it (p. 62; Statement 10,
p. 570). -/
theorem destinations :
    destination faithful = some .production ∧ destination reactive = some .denial ∧
      destination obscure = some .occultation := by decide

/-- Furet's first formula claims a production of the present without the
trace. His "underlying schema" (p. 57) produces only the extinguished
present, with no real present under a bar, so it has none of the three
destinations. It becomes a denial only once the faithful form is put under
the bar of `¬ε`, which gives the full reactive matheme ("In the end, we
re-encounter the matheme of the reactive subject in full", p. 58). -/
theorem furet_destinations :
    destination furet = some .production ∧ destination furet' = none := by decide

end Matheme

end BookI

end LogicsOfWorlds
