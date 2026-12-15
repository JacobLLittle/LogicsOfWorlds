/-
Being and Event, Meditation 34 (§3–5): names, referential values, canonical
names, and the name of the indiscernible.

Badiou: "a name is a multiple whose elements are pairs of names and
conditions" (p. 376), and the `♀`-referent of a name is "the set of
`♀`-referents of the names which participate in its nominal composition, if
they are paired with a condition which belongs to the generic part" (p. 380).

We formalize names as a well-founded inductive type (this is Badiou's
"stratification by nominal rank": the recursion is structural), referents as
`ZFSet`s, and prove the two results of §5: canonical names refer to their
multiple whatever the generic part (`S ⊆ S(♀)`), and the canonical name of
the generic part refers to the generic part itself (`♀ ∈ S(♀)`).

What is *not* formalized: the restriction to names that belong to a
denumerable transitive model `S`. Without that model the extension is the
whole universe; what survives is the calculus of names and referents that
Badiou's argument actually uses.
-/
import BeingAndEvent.Generic
import Mathlib.SetTheory.ZFC.Basic

universe u

namespace BeingAndEvent

/-- Names over the conditions `P`: a family of pairs `⟨name, condition⟩`. -/
inductive Name (P : Type u) : Type (u + 1)
  | mk (ι : Type u) (name : ι → Name P) (cond : ι → P) : Name P

namespace Name

variable {P : Type u}

/-- The referential value `R_♀(μ)` of a name, for a part `G` of the conditions. -/
noncomputable def ref (G : Set P) : Name P → ZFSet.{u}
  | mk ι μ π => ZFSet.range fun i : {i : ι // π i ∈ G} => ref G (μ i.val)

theorem mem_ref {G : Set P} {ι : Type u} {μ : ι → Name P} {π : ι → P} {x : ZFSet.{u}} :
    x ∈ ref G (mk ι μ π) ↔ ∃ i, π i ∈ G ∧ ref G (μ i) = x := by
  simp [ref, ZFSet.mem_range]

/-- Badiou's names of nominal rank 0, illustrated: the name `{⟨∅, π⟩}` has the
value `{∅}` if `π ∈ ♀` and `∅` otherwise (p. 379). -/
def rankZero (π : P) : Name P := mk PUnit (fun _ => mk PEmpty PEmpty.elim PEmpty.elim) fun _ => π

theorem ref_empty_name (G : Set P) : ref G (mk PEmpty PEmpty.elim PEmpty.elim) = ∅ := by
  ext x; simp [mem_ref]

theorem mem_ref_rankZero {G : Set P} {π : P} {x : ZFSet.{u}} :
    x ∈ ref G (rankZero π) ↔ π ∈ G ∧ x = ∅ := by
  simp [rankZero, mem_ref, ref_empty_name, eq_comm]

/-! ### Canonical names (p. 382) -/

variable [Preorder P] [OrderBot P]

/-- The canonical name `μ(a)` of a multiple: the pairs `⟨μ(β), ∅⟩` for `β ∈ a`,
where `∅` (here `⊥`) is the minimal condition. -/
def check : PSet.{u} → Name P
  | ⟨α, A⟩ => mk α (fun a => check (A a)) fun _ => ⊥

/-- **Canonical names refer to their multiple, whatever the generic part**
(p. 382): `R_♀(μ(a)) = a` as soon as the minimal condition is in `♀`. Hence
`S ⊆ S(♀)`. -/
theorem ref_check {G : Set P} (hG : (⊥ : P) ∈ G) (x : PSet.{u}) :
    ref G (check x) = ZFSet.mk x := by
  induction x with
  | mk α A ih =>
    ext z
    rw [check, mem_ref, ← ZFSet.mk_out z, ZFSet.mk_mem_iff, PSet.mem_def]
    constructor
    · rintro ⟨a, -, h⟩
      rw [ih a] at h
      exact ⟨a, ZFSet.exact h.symm⟩
    · rintro ⟨a, h⟩
      exact ⟨a, hG, by rw [ih a]; exact (ZFSet.sound h).symm⟩

/-- The canonical name of the generic part: the pairs `⟨μ(π), π⟩` for every
condition `π`, where conditions are realized as multiples by `e`. -/
noncomputable def genericName (e : P → ZFSet.{u}) : Name P :=
  mk P (fun p => check (e p).out) id

/-- **The indiscernible belongs to the extension** (p. 383): the value of the
canonical name of the generic part is (the image of) the generic part itself,
"a name, however, which does not discern it". -/
theorem mem_ref_genericName {G : Set P} (hG : (⊥ : P) ∈ G) (e : P → ZFSet.{u}) {x : ZFSet.{u}} :
    x ∈ ref G (genericName e) ↔ ∃ p ∈ G, e p = x := by
  rw [genericName, mem_ref]
  simp only [id, ref_check hG, ZFSet.mk_out]

/-- The same fixed name denotes different multiples for different generic
parts: a name for the indiscernible that does not discern it. -/
theorem ref_genericName_injective {G H : Set P} (hG : (⊥ : P) ∈ G) (hH : (⊥ : P) ∈ H)
    {e : P → ZFSet.{u}} (he : Function.Injective e)
    (h : ref G (genericName e) = ref H (genericName e)) : G = H := by
  ext p
  have key : ∀ {K : Set P}, (⊥ : P) ∈ K → (e p ∈ ref K (genericName e) ↔ p ∈ K) := by
    intro K hK
    rw [mem_ref_genericName hK]
    exact ⟨fun ⟨q, hq, hqp⟩ => he hqp ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩
  rw [← key hG, ← key hH, h]

end Name
end BeingAndEvent
