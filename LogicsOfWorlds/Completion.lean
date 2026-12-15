import LogicsOfWorlds.Repair

/-!
# Every sheaf on `T` comes from an object (Fourman–Scott completion)

`Repair.lean` shows that, up to atoms, Badiou's objects and relations embed
fully and faithfully into sheaves on the transcendental `T`. This file
supplies the remaining half of "a world is a Grothendieck topos": every
sheaf on `T` is, up to isomorphism, the sheaf of atoms of some object that
satisfies the postulate of materialism.

**Construction.** Given a sheaf `F` on `T`, take as elements all sections
`(p, s)` with `s ∈ F(p)`, and let `Id((p, s), (q, t))` be the largest degree
on which `s` and `t` agree. The existence of a section `s` is then exactly
its degree `p`, the postulate of materialism holds because matching families
glue, and the atoms of extent `p` correspond bijectively and naturally to
`F(p)`.

Sheaves are stated elementarily (presheaf on the frame `T` plus locality and
gluing for arbitrary covers), not via Mathlib's `CategoryTheory.Sites`.
-/

universe u

namespace LogicsOfWorlds

/-- A sheaf of sets on a frame, stated elementarily. -/
structure FrameSheaf (T : Type u) [Order.Frame T] where
  F : T → Type u
  res : ∀ {p q : T}, q ≤ p → F p → F q
  res_refl : ∀ {p : T} (s : F p), res le_rfl s = s
  res_res : ∀ {p q r : T} (hqp : q ≤ p) (hrq : r ≤ q) (s : F p),
    res hrq (res hqp s) = res (hrq.trans hqp) s
  /-- Locality: sections agreeing on a cover are equal. -/
  ext : ∀ {p : T} {ι : Type u} (r : ι → T) (hr : ∀ i, r i ≤ p), (⨆ i, r i) = p →
    ∀ s s' : F p, (∀ i, res (hr i) s = res (hr i) s') → s = s'
  /-- Gluing: matching families glue over the join. -/
  glue : ∀ {ι : Type u} (r : ι → T) (s : ∀ i, F (r i)),
    (∀ i j, res inf_le_left (s i) = res inf_le_right (s j)) →
    ∃ g : F (⨆ i, r i), ∀ i, res (le_iSup r i) g = s i

namespace FrameSheaf

variable {T : Type u} [Order.Frame T] (S : FrameSheaf T)

/-- Elements of the associated object: all sections. -/
abbrev Elt : Type u := Σ p : T, S.F p

/-- `x` and `y` agree on `r`. -/
def Agree (x y : S.Elt) (r : T) : Prop :=
  ∃ (h₁ : r ≤ x.1) (h₂ : r ≤ y.1), S.res h₁ x.2 = S.res h₂ y.2

/-- The degree of identity: the largest degree of agreement. -/
def IdF (x y : S.Elt) : T := sSup {r | S.Agree x y r}

theorem agree_mono {x y : S.Elt} {r r' : T} (h : S.Agree x y r) (hr : r' ≤ r) :
    S.Agree x y r' := by
  obtain ⟨h₁, h₂, he⟩ := h
  refine ⟨hr.trans h₁, hr.trans h₂, ?_⟩
  have := congrArg (S.res hr) he
  rwa [S.res_res, S.res_res] at this

theorem IdF_le_left (x y : S.Elt) : S.IdF x y ≤ x.1 := sSup_le fun _ ⟨h, _, _⟩ => h
theorem IdF_le_right (x y : S.Elt) : S.IdF x y ≤ y.1 := sSup_le fun _ ⟨_, h, _⟩ => h

/-- Locality makes agreement closed under joins: `x` and `y` agree on
`Id(x, y)` itself. -/
theorem agree_IdF (x y : S.Elt) : S.Agree x y (S.IdF x y) := by
  refine ⟨S.IdF_le_left x y, S.IdF_le_right x y, ?_⟩
  let ι : Type u := {r // S.Agree x y r}
  apply S.ext (ι := ι) (fun i => i.1) (fun i => le_sSup i.2)
  · exact (sSup_eq_iSup' {r | S.Agree x y r}).symm
  · intro i
    have he := i.2.choose_spec.choose_spec
    exact (S.res_res (S.IdF_le_left x y) _ x.2).trans
      (he.trans (S.res_res (S.IdF_le_right x y) _ y.2).symm)

theorem agree_iff (x y : S.Elt) (r : T) : S.Agree x y r ↔ r ≤ S.IdF x y :=
  ⟨fun h => le_sSup h, fun h => S.agree_mono (S.agree_IdF x y) h⟩

theorem agree_symm {x y : S.Elt} {r : T} (h : S.Agree x y r) : S.Agree y x r := by
  obtain ⟨h₁, h₂, he⟩ := h
  exact ⟨h₂, h₁, he.symm⟩

theorem agree_trans {x y z : S.Elt} {r : T} (h : S.Agree x y r) (h' : S.Agree y z r) :
    S.Agree x z r := by
  obtain ⟨h₁, h₂, he⟩ := h
  obtain ⟨h₂', h₃, he'⟩ := h'
  exact ⟨h₁, h₃, he.trans he'⟩

/-- The object associated with a sheaf. -/
def toAppearing : Appearing T S.Elt where
  Id := S.IdF
  symm x y := le_antisymm ((S.agree_iff y x _).mp (S.agree_symm (S.agree_IdF x y)))
    ((S.agree_iff x y _).mp (S.agree_symm (S.agree_IdF y x)))
  trans x y z := by
    rw [← S.agree_iff]
    exact S.agree_trans (S.agree_mono (S.agree_IdF x y) inf_le_left)
      (S.agree_mono (S.agree_IdF y z) inf_le_right)

/-- The existence of a section is its degree. -/
theorem E_eq (x : S.Elt) : S.toAppearing.E x = x.1 := by
  apply le_antisymm (S.IdF_le_left x x)
  rw [← S.agree_iff]
  exact ⟨le_rfl, le_rfl, rfl⟩

/-- **The postulate of materialism holds** for the object of a sheaf: every
atom is prescribed by a section, obtained by gluing. -/
theorem materialist : S.toAppearing.Materialist := by
  intro α hα
  have hαx : ∀ x : S.Elt, α x ≤ x.1 := fun x => by
    have := hα.ax2 x x
    rw [inf_idem] at this
    exact this.trans (S.IdF_le_left x x)
  -- The family `x ↦ x.2 restricted to α(x)` matches.
  obtain ⟨g, hg⟩ := S.glue (ι := S.Elt) α (fun x => S.res (hαx x) x.2) (by
    intro x y
    rw [S.res_res, S.res_res]
    have hag : S.Agree x y (α x ⊓ α y) := (S.agree_iff x y _).mpr (hα.ax2 x y)
    obtain ⟨_, _, he⟩ := hag
    exact he)
  let a : S.Elt := ⟨⨆ x, α x, g⟩
  refine ⟨a, funext fun y => le_antisymm ?_ ?_⟩
  · -- α(y) ≤ Id(a, y): `a` and `y` agree on α(y).
    change α y ≤ S.IdF a y
    rw [← S.agree_iff]
    exact ⟨le_iSup α y, hαx y, hg y⟩
  · -- Id(a, y) ≤ α(y): on each α(x) ∩ Id(a, y), `x` and `y` agree.
    change S.IdF a y ≤ α y
    have hr : S.IdF a y ≤ ⨆ x, α x := S.IdF_le_left a y
    calc S.IdF a y = S.IdF a y ⊓ ⨆ x, α x := (inf_eq_left.mpr hr).symm
      _ = ⨆ x, S.IdF a y ⊓ α x := inf_iSup_eq _ _
      _ ≤ α y := iSup_le fun x => by
        have hxa : S.Agree x a (α x) := S.agree_symm ⟨le_iSup α x, hαx x, hg x⟩
        have hay : S.Agree a y (S.IdF a y) := S.agree_IdF a y
        have hxy : S.Agree x y (α x ⊓ S.IdF a y) :=
          S.agree_trans (S.agree_mono hxa inf_le_left) (S.agree_mono hay inf_le_right)
        have hle : α x ⊓ S.IdF a y ≤ S.IdF x y := (S.agree_iff x y _).mp hxy
        calc S.IdF a y ⊓ α x ≤ α x ⊓ S.toAppearing.Id x y := le_inf inf_le_right
                (by rw [inf_comm]; exact hle)
          _ ≤ α y := hα.ax1 x y

/-! ## The sheaf of atoms of this object is `F` -/

/-- The comparison map `F(p) → Sec(p)`, `s ↦ Id((p, s), -)`. -/
def toSec (p : T) (s : S.F p) : S.Elt → T := S.toAppearing.atomOf ⟨p, s⟩

theorem toSec_mem (p : T) (s : S.F p) : S.toSec p s ∈ S.toAppearing.Sec p := by
  refine ⟨S.toAppearing.atomOf_isAtom _, ?_⟩
  rw [toSec, Appearing.extent_atomOf, S.E_eq]

/-- Injective. -/
theorem toSec_injective (p : T) {s s' : S.F p} (h : S.toSec p s = S.toSec p s') : s = s' := by
  have hId : S.IdF ⟨p, s⟩ ⟨p, s'⟩ = p := by
    have := congrFun h ⟨p, s'⟩
    change S.IdF ⟨p, s⟩ ⟨p, s'⟩ = S.toAppearing.E ⟨p, s'⟩ at this
    rw [this, S.E_eq]
  obtain ⟨h₁, h₂, he⟩ := (S.agree_iff ⟨p, s⟩ ⟨p, s'⟩ p).mpr hId.ge
  exact (S.res_refl s).symm.trans (he.trans (S.res_refl s'))

/-- Surjective onto sections of extent `p` (this is where the postulate,
proved above by gluing, is used). -/
theorem toSec_surjective (p : T) (α : S.Elt → T) (hα : α ∈ S.toAppearing.Sec p) :
    ∃ s, α = S.toSec p s := by
  obtain ⟨⟨q, t⟩, ha⟩ := S.materialist α hα.1
  have hq : q = p := by
    have := hα.2
    rw [ha, Appearing.extent_atomOf, S.E_eq] at this
    exact this
  subst hq
  exact ⟨t, ha⟩

/-- Natural: the comparison commutes with restriction. -/
theorem toSec_res {p q : T} (h : q ≤ p) (s : S.F p) :
    S.toSec q (S.res h s) = Appearing.res (S.toSec p s) q := by
  funext y
  change S.IdF ⟨q, S.res h s⟩ y = S.IdF ⟨p, s⟩ y ⊓ q
  apply le_antisymm
  · obtain ⟨h₁, h₂, he⟩ := S.agree_IdF ⟨q, S.res h s⟩ y
    refine le_inf ((S.agree_iff _ _ _).mp ⟨h₁.trans h, h₂, ?_⟩) h₁
    rw [← he, S.res_res]
  · have hag := S.agree_mono (S.agree_IdF ⟨p, s⟩ y) (inf_le_left : S.IdF ⟨p, s⟩ y ⊓ q ≤ _)
    obtain ⟨h₁, h₂, he⟩ := hag
    rw [← S.agree_iff]
    refine ⟨inf_le_right, h₂, ?_⟩
    rw [S.res_res]
    exact he

end FrameSheaf

end LogicsOfWorlds
