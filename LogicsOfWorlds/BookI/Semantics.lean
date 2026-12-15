import LogicsOfWorlds.BookI.Matheme
import LogicsOfWorlds.BookV.Event
import LogicsOfWorlds.Body

/-!
# Book I in the Greater Logic: the trace, the present, and what the
# connectives can mean

Book I is written "as though" the Greater Logic were not yet available
(p. 45–50), but the later books tell us how its letters are to be read:

* the trace `ε` is "the prior inexistent which, under the effect of the site,
  has taken the maximal value. In the post-evental world, we therefore have
  `Eε = M`" (dictionary, p. 597; Book V p. 394: "the generic form of the
  evental trace, named `ε` in Book I");
* the body is "composed of all the elements of a site which incorporate
  themselves to an evental present" (p. 581), i.e. `{x | Id(x, ε) = Ex}`
  (p. 587, Book VII p. 484);
* the present is "a predicate attributable to consequences: `(π = ε → ( ))`"
  (p. 453), "the set of consequences of the evental trace, as realized by
  the successive treatment of points" (p. 52).

And the Greater Logic has its own `⇒` (dependence, Heyting implication) and
`¬` (the reverse, Heyting complement), which Book V uses for consequence:
"`(EA ⇒ EØA) = M`" (p. 394).

This file checks what happens when Book I is read with these resources.

1. **Incorporation is the production of consequences.** An element belongs to
   the body exactly when its identity with the trace equals the degree to
   which it is a consequence of the trace (`mem_body_iff_conseq`). This makes
   precise Badiou's "incorporation into the present, which can also be
   understood as a production of consequences" (p. 52).
2. **The present as a predicate is just existence.** Since `Eε = M`, the
   degree `ε → x` is `Ex` for every `x` (`presentDeg_eq_E`). So "`π = ε → ( )`"
   does not single out the body or anything the subject does: every element
   that exists after the event is a consequence of the trace to exactly the
   degree it exists, incorporated or not (`NoDeath.site_present_not_body`).
3. **The negation of the trace is empty after the event.** With the Greater
   Logic's `⇒` and `¬`, and *whatever* one takes the bar, erasure and
   extinction to mean, every formula `¬ε ⇒ X` takes the maximal value in the
   post-evental world (`eval_negTrace_imp`). So the dominant statement of the
   obscure subject, `C ⇒ (¬ε ⇒ ¬¢)`, and both of Furet's formulas, are true
   *ex falso*, whatever the full body `C` and the present are
   (`obscure_dominant_top`, `obscure_indep_body`). In the world before the
   event the same formulas have content (`eval_negTrace_imp_before`). So the
   reactive and obscure figures only make sense if their negation of the
   trace is read from the old indexing, as a refusal of the passage that
   Book V describes.
-/

namespace LogicsOfWorlds

namespace BookI

open Matheme

variable {T : Type*} [Order.Frame T]

/-! ## 1–2. The trace, the body, the present as a predicate -/

section Present

variable {A : Type*} (C : BookV.Change T A)

/-- The trace of the event: the former proper inexistent (Book V, p. 394;
dictionary, p. 597). -/
def trace : A := C.inex

/-- After an event the trace exists maximally: `Eε = M` (p. 597). -/
theorem trace_max {C : BookV.Change T A} (h : C.IsEvent) : C.after.E (trace C) = ⊤ :=
  h.absolutizes

/-- Before the event the trace inexisted. -/
theorem trace_before : C.before.E (trace C) = ⊥ := C.inex_before

/-- The body (Book VII p. 485; dictionary p. 581). -/
def body : Set A := C.after.body (trace C)

/-- The present as a predicate on elements, "`π = ε → ( )`" (p. 453): the
degree to which `x` is a consequence of the trace, with Book V's consequence
`EA ⇒ EB` (p. 370, p. 392). -/
def presentDeg (x : A) : T := BookV.conseq C.after (trace C) x

/-- **The present predicate collapses to existence.** -/
theorem presentDeg_eq_E {C : BookV.Change T A} (h : C.IsEvent) (x : A) :
    presentDeg C x = C.after.E x := by
  simp [presentDeg, BookV.conseq, trace_max h]

/-- **Incorporation is the production of consequences** (p. 52): `x` is in
the body iff its identity with the trace equals the degree to which it is a
consequence of the trace. -/
theorem mem_body_iff_conseq {C : BookV.Change T A} (h : C.IsEvent) (x : A) :
    x ∈ body C ↔ C.after.Id x (trace C) = presentDeg C x := by
  rw [presentDeg_eq_E h]
  exact eq_comm

end Present

/-- In the event `BookV.NoDeath` (`0 = Ø`, `1 = Ø'`, `2 = s`), the site `s`
exists maximally after the event, so it is a consequence of the trace to the
maximal degree, but it is not incorporated into the body. So the present as a
predicate does not measure incorporation. -/
theorem NoDeath.site_present_not_body :
    presentDeg BookV.NoDeath.C 2 = ⊤ ∧ (2 : Fin 3) ∉ body BookV.NoDeath.C := by
  refine ⟨?_, ?_⟩
  · rw [presentDeg_eq_E BookV.NoDeath.isEvent]
    change (BookV.Discrete.obj (· ≠ (1 : Fin 3))).E 2 = ⊤
    rw [BookV.Discrete.E_obj]
    exact eq_true (by decide)
  · intro hmem
    change (BookV.Discrete.obj (· ≠ (1 : Fin 3))).E 2 =
      (BookV.Discrete.obj (· ≠ (1 : Fin 3))).Id 2 0 at hmem
    rw [BookV.Discrete.E_obj] at hmem
    have h2 : ((2 : Fin 3) ≠ 1) = ((2 : Fin 3) = 0 ∧ (2 : Fin 3) ≠ 1) := hmem
    have : (2 : Fin 3) = 0 := (h2 ▸ (by decide : (2 : Fin 3) ≠ 1)).1
    exact absurd this (by decide)

/-! ## 3. Degree semantics of the mathemes

An interpretation sends the letters to degrees of `T`, reads `⇒` as
dependence (Heyting implication) and `¬` as the reverse (Heyting
complement), as Badiou does in Books II and V, and leaves the three
operations that have no Greater-Logic counterpart (bar, erasure, extinction)
as arbitrary functions. -/

/-- An interpretation of the subjective formalism in a transcendental. -/
structure Interp (T : Type*) [Order.Frame T] where
  letter : Letter → T
  bar : T → T → T
  erase : T → T
  extinct : T → T

/-- The value of a matheme. -/
def eval (I : Interp T) : Matheme → T
  | .letter l => I.letter l
  | .bar a b => I.bar (eval I a) (eval I b)
  | .imp a b => eval I a ⇨ eval I b
  | .neg a => (eval I a)ᶜ
  | .erase a => I.erase (eval I a)
  | .extinct a => I.extinct (eval I a)

/-- **After the event, `¬ε ⇒ X` is maximally true for every `X`.** -/
theorem eval_negTrace_imp (I : Interp T) (h : I.letter .trace = ⊤) (X : Matheme) :
    eval I (imp (neg ε) X) = ⊤ := by
  simp [eval, Matheme.ε, h]

/-- Before the event the same formula is worth exactly `X`. -/
theorem eval_negTrace_imp_before (I : Interp T) (h : I.letter .trace = ⊥) (X : Matheme) :
    eval I (imp (neg ε) X) = eval I X := by
  simp [eval, Matheme.ε, h]

/-- The dominant statement of the obscure subject is true *ex falso* after
the event, whatever the full body `C`. -/
theorem obscure_dominant_top (I : Interp T) (h : I.letter .trace = ⊤) :
    eval I (imp C (imp (neg ε) (neg slashC))) = ⊤ := by
  change eval I C ⇨ eval I (imp (neg ε) (neg slashC)) = ⊤
  rw [eval_negTrace_imp I h, himp_top]

/-- Hence the obscure matheme is worth `bar(M, π)`: it does not depend on the
full body at all. "The fictive transcendent body" (p. 61) is fictive in a
precise sense: it makes no difference to the value. -/
theorem obscure_eval (I : Interp T) (h : I.letter .trace = ⊤) :
    eval I obscure = I.bar ⊤ (I.letter .present) := by
  change I.bar (eval I (imp C (imp (neg ε) (neg slashC)))) (I.letter .present) = _
  rw [obscure_dominant_top I h]

theorem obscure_indep_body (I : Interp T) (h : I.letter .trace = ⊤) (c : T) :
    eval { I with letter := Function.update I.letter .body c } obscure = eval I obscure := by
  rw [obscure_eval I h, obscure_eval _ (by simp [Function.update, h])]
  simp [Function.update]

/-- Both of Furet's formulas (p. 57) are true *ex falso* after the event. -/
theorem furet_top (I : Interp T) (h : I.letter .trace = ⊤) :
    eval I furet = ⊤ ∧ eval I furet' = ⊤ :=
  ⟨eval_negTrace_imp I h _, eval_negTrace_imp I h _⟩

/-- The reactive matheme: its dominant instance `¬ε` is worth `µ`. -/
theorem reactive_eval (I : Interp T) (h : I.letter .trace = ⊤) :
    eval I reactive = I.bar ⊥ (eval I faithful) ⇨ I.extinct (I.letter .present) := by
  simp [reactive, eval, Matheme.ε, Matheme.πExt, Matheme.π, h]

/-- The interpretation induced by an event: the trace is evaluated by its
existence in the world `W` (before or after). -/
def interpAt {A : Type*} (W : Appearing T A) (ε : A) (I : Interp T) : Interp T :=
  { I with letter := Function.update I.letter .trace (W.E ε) }

/-- Read in the world after an event, `¬ε ⇒ X` is empty. -/
theorem negTrace_after {A : Type*} {C : BookV.Change T A} (h : C.IsEvent) (I : Interp T)
    (X : Matheme) : eval (interpAt C.after (trace C) I) (imp (neg ε) X) = ⊤ :=
  eval_negTrace_imp _ (by simp [interpAt, trace_max h]) X

/-- Read in the world before the event, `¬ε ⇒ X` is worth `X`. -/
theorem negTrace_before {A : Type*} (C : BookV.Change T A) (I : Interp T) (X : Matheme) :
    eval (interpAt C.before (trace C) I) (imp (neg ε) X) =
      eval (interpAt C.before (trace C) I) X :=
  eval_negTrace_imp_before _ (by simp [interpAt, trace_before]) X

/-! ## The reactive bar at the level of elements

Read element-wise, "the imposition on the body of the faithful subject of a
subordination to the negation of the evental trace" (dictionary, p. 595)
means `x < n` for some `n` standing for `¬ε`. If `n` is anything that inexists
(after the event, the new inexistent of `BookV.IsEvent.exists_new_inexistent`)
then everything subordinated to it inexists too. So the element-level
reading of the reactive bar is already the destruction `¬¢` that Badiou
reserves for the obscure subject. -/

theorem inexistent_of_le_inexistent {A : Type*} (W : Appearing T A) {x n : A}
    (hxn : W.Le x n) (hn : W.E n = ⊥) : W.E x = ⊥ := by
  apply le_bot_iff.mp
  calc W.E x = W.Id x n := hxn
    _ ≤ W.E n := W.Id_le_E_right x n
    _ = ⊥ := hn

end BookI

end LogicsOfWorlds
