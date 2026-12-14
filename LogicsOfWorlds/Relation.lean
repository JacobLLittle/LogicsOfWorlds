import LogicsOfWorlds.Functor

/-!
# Book IV, Section 3: Relations between objects (LoW pp. 335–352)

Badiou defines a relation between objects `(A, α)` and `(B, β)` as a
function `ρ : A → B` that conserves existence and localization (p. 337):

* `Eρ(a) = Ea`
* `ρ(a ⌠ p) = ρ(a) ⌠ p`

Since `a ⌠ p` names an atom, not a unique element, we read the second
condition as: *whenever `b` realizes `a ⌠ p`, `ρ(b)` realizes `ρ(a) ⌠ p`*.

Contents:
* lemma A (Book III appendix), P.8, P.9, P.10;
* the proper inexistent `∅_A` (pp. 341–343), with a counterexample to its
  literal uniqueness;
* the **second constitutive thesis of materialism** (Appendix, pp. 345–352):
  every relation is universally exposed by its graph.
-/

namespace LogicsOfWorlds

variable {T : Type*} [Order.Frame T]

namespace Appearing

variable {A : Type*} (W : Appearing T A)

/-- **Lemma A** (Book III appendix, used p. 338): `a ⌠ Id(a, b) = b ⌠ Id(a, b)`. -/
theorem lemmaA (a b : A) : W.loc a (W.Id a b) = W.loc b (W.Id a b) := by
  have key : ∀ a b x : A, W.Id a x ⊓ W.Id a b ≤ W.Id b x ⊓ W.Id a b := by
    intro a b x
    refine le_inf ?_ inf_le_right
    rw [inf_comm, W.symm a b]
    exact W.trans b a x
  funext x
  simp only [loc, atomOf]
  apply le_antisymm (key a b x)
  have := key b a x
  rwa [W.symm b a] at this

end Appearing

/-- A **relation** between objects (p. 336–337). -/
structure Relation {A B : Type*} (WA : Appearing T A) (WB : Appearing T B) where
  toFun : A → B
  map_E : ∀ a, WB.E (toFun a) = WA.E a
  map_loc : ∀ a b p, WA.Realizes b a p → WB.Realizes (toFun b) (toFun a) p

namespace Relation

variable {A B : Type*} {WA : Appearing T A} {WB : Appearing T B} (ρ : Relation WA WB)

/-- **P.8** (p. 338): a relation does not create difference,
`α(a, b) ≤ β(ρ(a), ρ(b))`.

**NOTE.** The proof needs an element realizing `a ⌠ α(a, b)`, so it uses the
postulate of materialism for the source object. Badiou's relations are always
between objects, so this is within his assumptions, but the dependence is not
visible in his derivation. -/
theorem P8 (hM : WA.Materialist) (a b : A) :
    WA.Id a b ≤ WB.Id (ρ.toFun a) (ρ.toFun b) := by
  obtain ⟨p, hpdef⟩ : ∃ p, p = WA.Id a b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := hM _ (WA.loc_isAtom a p)
  have hca : WA.Realizes c a p := hc.symm
  have hcb : WA.Realizes c b p := hca.trans (hpdef ▸ WA.lemmaA a b)
  have h1 := ρ.map_loc a c p hca
  have h2 := ρ.map_loc b c p hcb
  have hloc : WB.loc (ρ.toFun a) p = WB.loc (ρ.toFun b) p := h1.symm.trans h2
  have hx := congrFun hloc (ρ.toFun a)
  simp only [Appearing.loc, Appearing.atomOf] at hx
  -- β(ρa, ρa) ∩ p = β(ρb, ρa) ∩ p, and p ≤ Ea = Eρa
  have hp : p ≤ WB.Id (ρ.toFun a) (ρ.toFun a) := by
    change p ≤ WB.E (ρ.toFun a)
    rw [ρ.map_E]
    exact hpdef ▸ WA.Id_le_E_left a b
  rw [inf_eq_right.mpr hp] at hx
  rw [WB.symm, ← hpdef]
  exact hx ▸ inf_le_left

/-- **P.9** (p. 339): relations conserve compatibility. -/
theorem P9 (hM : WA.Materialist) {a b : A} (h : WA.Compat a b) :
    WB.Compat (ρ.toFun a) (ρ.toFun b) := by
  rw [Appearing.P3] at h ⊢
  rw [ρ.map_E, ρ.map_E]
  exact h.trans (ρ.P8 hM a b)

/-- **P.10** (p. 339): relations conserve the onto-logical order. -/
theorem P10 (hM : WA.Materialist) {a b : A} (h : WA.Le a b) :
    WB.Le (ρ.toFun a) (ρ.toFun b) := by
  rw [Appearing.P4] at h ⊢
  refine ⟨ρ.P9 hM h.1, ?_⟩
  rw [ρ.map_E, ρ.map_E]
  exact h.2

/-- Relations conserve inexistence (p. 343): `ρ(∅_A)` is inexistent. -/
theorem map_inexistent {a : A} (ha : WA.E a = ⊥) : WB.E (ρ.toFun a) = ⊥ := by
  rw [ρ.map_E, ha]

end Relation

/-! ## The proper inexistent (pp. 341–343) -/

namespace Appearing

variable {A : Type*} (W : Appearing T A)

/-- Under the postulate, every object has an inexistent element. -/
theorem exists_inexistent (hM : W.Materialist) : ∃ z, W.E z = ⊥ := by
  have hatom : W.IsAtom (fun _ => ⊥) := ⟨fun _ _ => inf_le_left, fun _ _ => by simp⟩
  obtain ⟨z, hz⟩ := hM _ hatom
  exact ⟨z, by change W.Id z z = ⊥; exact (congrFun hz z).symm⟩

/-- All inexistent elements prescribe the same (null) atom. -/
theorem inexistent_atom {z : A} (hz : W.E z = ⊥) : W.atomOf z = fun _ => ⊥ := by
  funext x
  exact le_bot_iff.mp (hz ▸ W.Id_le_E_left z x)

end Appearing

/-- **Counterexample to "the" proper inexistent.** Badiou speaks of *the*
proper inexistent `∅_A` of an object. On `A = Fin 2` with every identity
false (in `Prop`), the postulate holds and both elements are inexistent. -/
def twoInexistents : Appearing Prop (Fin 2) where
  Id _ _ := False
  symm _ _ := rfl
  trans _ _ _ h := h.1

theorem twoInexistents_spec :
    twoInexistents.Materialist ∧ twoInexistents.E 0 = ⊥ ∧ twoInexistents.E 1 = ⊥ ∧
      (0 : Fin 2) ≠ 1 := by
  refine ⟨fun α hα => ⟨0, funext fun x => propext ⟨fun h => ?_, False.elim⟩⟩,
    rfl, rfl, by decide⟩
  exact hα.ax2 x x ⟨h, h⟩

/-! ## The second constitutive thesis of materialism (Appendix, pp. 345–352)

Badiou proves that every relation `ρ` is *universally exposed*: its graph
`F_ρ = {(a, ρ(a))}`, with identity `υ = α ∩ β`, is an object with relations
`f, g` to `A` and `B` such that `ρ ∘ f = g`, and every other such "exponent"
factors uniquely through it. -/

namespace Relation

variable {A B : Type*} {WA : Appearing T A} {WB : Appearing T B} (ρ : Relation WA WB)

/-- The graph of `ρ`. -/
abbrev Graph : Type _ := {q : A × B // q.2 = ρ.toFun q.1}

/-- Identity on the graph: `υ((a, ρa), (a', ρa')) = α(a, a') ∩ β(ρa, ρa')`
(Lemma 3, p. 348). -/
def graphApp : Appearing T ρ.Graph where
  Id q q' := WA.Id q.1.1 q'.1.1 ⊓ WB.Id q.1.2 q'.1.2
  symm q q' := by rw [WA.symm, WB.symm]
  trans q q' q'' := by
    calc WA.Id q.1.1 q'.1.1 ⊓ WB.Id q.1.2 q'.1.2 ⊓ (WA.Id q'.1.1 q''.1.1 ⊓ WB.Id q'.1.2 q''.1.2)
        = (WA.Id q.1.1 q'.1.1 ⊓ WA.Id q'.1.1 q''.1.1) ⊓
            (WB.Id q.1.2 q'.1.2 ⊓ WB.Id q'.1.2 q''.1.2) := by ac_rfl
      _ ≤ _ := inf_le_inf (WA.trans _ _ _) (WB.trans _ _ _)

/-- With the postulate on `A`, `υ` reduces to `α` (p. 348, via P.8). -/
theorem graph_Id (hM : WA.Materialist) (q q' : ρ.Graph) :
    ρ.graphApp.Id q q' = WA.Id q.1.1 q'.1.1 := by
  change WA.Id q.1.1 q'.1.1 ⊓ WB.Id q.1.2 q'.1.2 = _
  rw [q.2, q'.2]
  exact inf_eq_left.mpr (ρ.P8 hM _ _)

/-- **Lemma 4** (p. 349): the graph satisfies the postulate of materialism. -/
theorem graph_materialist (hM : WA.Materialist) : ρ.graphApp.Materialist := by
  intro ε hε
  let toG : A → ρ.Graph := fun a => ⟨(a, ρ.toFun a), rfl⟩
  have hυ := ρ.graph_Id hM
  have hstar : WA.IsAtom (fun a => ε (toG a)) := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · have := hε.ax1 (toG x) (toG y); rwa [hυ] at this
    · have := hε.ax2 (toG x) (toG y); rwa [hυ] at this
  obtain ⟨c, hc⟩ := hM _ hstar
  refine ⟨toG c, funext fun q => ?_⟩
  obtain ⟨⟨a, b⟩, hq⟩ := q
  change b = ρ.toFun a at hq
  subst hq
  have := congrFun hc a
  simp only [Appearing.atomOf] at this ⊢
  rw [hυ]
  exact this

/-- Projection `f : F_ρ → A` is a relation (Lemma 5, p. 350). -/
def fst (hM : WA.Materialist) : Relation ρ.graphApp WA where
  toFun q := q.1.1
  map_E q := by
    change WA.Id q.1.1 q.1.1 = ρ.graphApp.Id q q
    rw [ρ.graph_Id hM]
  map_loc q q' p h := by
    funext x
    obtain ⟨⟨a, b⟩, hq⟩ := q'
    change b = ρ.toFun a at hq
    subst hq
    have := congrFun h ⟨(x, ρ.toFun x), rfl⟩
    simp only [Appearing.atomOf, Appearing.loc] at this ⊢
    rwa [ρ.graph_Id hM, ρ.graph_Id hM] at this

/-- Projection `g : F_ρ → B` is a relation (Lemma 5, p. 350–351). -/
def snd (hM : WA.Materialist) : Relation ρ.graphApp WB where
  toFun q := q.1.2
  map_E q := by
    rw [q.2, ρ.map_E]
    change WA.Id q.1.1 q.1.1 = ρ.graphApp.Id q q
    rw [ρ.graph_Id hM]
  map_loc q q' p h := by
    -- `q'` realizes `q ⌠ p` in the graph, so `q'.1` realizes `q.1 ⌠ p` in `A`;
    -- apply `ρ`.
    have hA := (ρ.fst hM).map_loc q q' p h
    have := ρ.map_loc _ _ p hA
    change WB.Realizes q'.1.2 q.1.2 p
    rw [q.2, q'.2]
    exact this

/-- **Universal exposure** (Lemma 6, pp. 351–352): for any object `C` with
relations `l : C → A`, `m : C → B` such that `ρ ∘ l = m`, there is exactly one
function `k : C → F_ρ` with `f ∘ k = l` and `g ∘ k = m`, and it is a
relation. -/
theorem universal {C : Type*} {WC : Appearing T C} (l : Relation WC WA) (m : Relation WC WB)
    (hlm : ∀ c, ρ.toFun (l.toFun c) = m.toFun c) :
    ∃ k : Relation WC ρ.graphApp,
      (∀ c, (k.toFun c).1 = (l.toFun c, m.toFun c)) ∧
      ∀ k' : C → ρ.Graph, (∀ c, (k' c).1.1 = l.toFun c) → (∀ c, (k' c).1.2 = m.toFun c) →
        k' = k.toFun := by
  refine ⟨⟨fun c => ⟨(l.toFun c, m.toFun c), (hlm c).symm⟩, fun c => ?_, fun c c' p h => ?_⟩,
    fun c => rfl, fun k' h1 h2 => funext fun c => Subtype.ext (Prod.ext (h1 c) (h2 c))⟩
  · change WA.Id (l.toFun c) (l.toFun c) ⊓ WB.Id (m.toFun c) (m.toFun c) = WC.E c
    change WA.E (l.toFun c) ⊓ WB.E (m.toFun c) = WC.E c
    rw [l.map_E, m.map_E, inf_idem]
  · have hl := l.map_loc c c' p h
    have hm := m.map_loc c c' p h
    funext y
    have h1 := congrFun hl y.1.1
    have h2 := congrFun hm y.1.2
    simp only [Appearing.atomOf, Appearing.loc] at h1 h2 ⊢
    change WA.Id (l.toFun c') y.1.1 ⊓ WB.Id (m.toFun c') y.1.2 =
      WA.Id (l.toFun c) y.1.1 ⊓ WB.Id (m.toFun c) y.1.2 ⊓ p
    rw [h1, h2]
    ac_nf

end Relation

end LogicsOfWorlds
