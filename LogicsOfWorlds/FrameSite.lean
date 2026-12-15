import LogicsOfWorlds.Completion
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Category.Preorder

/-!
# The transcendental as a site

Badiou calls a subset `Θ ⊆ T` a **territory** of `p` when `p` is its
envelope, `p = ΣΘ` (p. 294). Territories are what the complete form of the
onto-logy of worlds glues over. In sheaf theory they are the covering
families of a Grothendieck topology on `T`, viewed as a category whose
morphisms `q ⟶ p` are the inequalities `q ≤ p`: a sieve covers `p` when the
envelope of its members is `p`.

This file

* defines that topology, `frameTopology T`, and checks the three axioms of a
  Grothendieck topology;
* proves that it is Mathlib's **canonical topology** on `T`, the largest
  topology for which every representable presheaf is a sheaf
  (`frameTopology_eq_canonical`). So Badiou's territories are not one choice
  among several: they are the topology the transcendental carries by itself;
* connects Mathlib's sheaves of sets on `(T, frameTopology T)` with the
  elementary `FrameSheaf` of `Completion.lean`, in both directions
  (`FrameSheaf.ofSheaf`, `FrameSheaf.toSheaf`).
-/

universe u

open CategoryTheory Opposite

namespace LogicsOfWorlds

variable (T : Type u) [Order.Frame T]

/-- **The topology of territories.** A sieve `S` on `p` covers `p` when `p`
is the envelope of the degrees `q` with `q ⟶ p` in `S`, i.e. when the members
of `S` form a territory of `p` (p. 294). -/
def frameTopology : GrothendieckTopology T where
  sieves p := {S | p ≤ sSup {q | ∃ f : q ⟶ p, S.arrows f}}
  top_mem' p := le_sSup ⟨𝟙 p, trivial⟩
  pullback_stable' p r S f hS := by
    -- `r = r ∩ p ≤ Σ_{q ∈ S} r ∩ q`, and each `r ∩ q` lies in the pulled-back sieve.
    change r ≤ sSup _
    have hrp : r ≤ p := leOfHom f
    calc r = r ⊓ p := (inf_eq_left.mpr hrp).symm
      _ ≤ r ⊓ sSup {q | ∃ g : q ⟶ p, S.arrows g} := inf_le_inf_left r hS
      _ = ⨆ q ∈ {q | ∃ g : q ⟶ p, S.arrows g}, r ⊓ q := inf_sSup_eq
      _ ≤ _ := by
        refine iSup₂_le fun q ⟨g, hg⟩ => le_sSup ⟨homOfLE inf_le_left, ?_⟩
        change S.arrows (homOfLE inf_le_left ≫ f)
        have e : (homOfLE inf_le_left : r ⊓ q ⟶ r) ≫ f = homOfLE inf_le_right ≫ g :=
          Subsingleton.elim _ _
        rw [e]
        exact S.downward_closed hg _
  transitive' p S hS R hR := by
    change p ≤ sSup _
    refine (show p ≤ _ from hS).trans (sSup_le fun q ⟨f, hf⟩ => ?_)
    exact (show q ≤ _ from hR hf).trans (sSup_le fun r ⟨g, hg⟩ => le_sSup ⟨g ≫ f, hg⟩)

variable {T}

theorem mem_frameTopology {p : T} {S : Sieve p} :
    S ∈ frameTopology T p ↔ p ≤ sSup {q | ∃ f : q ⟶ p, S.arrows f} := Iff.rfl

/-- A family of degrees `r i ≤ p` whose envelope is `p` generates a covering
sieve. -/
theorem generate_mem_frameTopology {p : T} {ι : Type*} (r : ι → T) (hr : ∀ i, r i ≤ p)
    (hsup : p ≤ ⨆ i, r i) :
    Sieve.generate (Presieve.ofArrows r fun i => homOfLE (hr i)) ∈ frameTopology T p :=
  hsup.trans (iSup_le fun i =>
    le_sSup ⟨homOfLE (hr i), r i, 𝟙 _, homOfLE (hr i), Presieve.ofArrows.mk i,
      Category.id_comp _⟩)

/-- For a sheaf on `(T, frameTopology T)`, the sheaf condition holds for every
family of degrees whose envelope is `p`. -/
theorem isSheafFor_ofArrows {P : Tᵒᵖ ⥤ Type u} (hP : Presheaf.IsSheaf (frameTopology T) P)
    {p : T} {ι : Type*} (r : ι → T) (hr : ∀ i, r i ≤ p) (hsup : p ≤ ⨆ i, r i) :
    Presieve.IsSheafFor P (Presieve.ofArrows r fun i => homOfLE (hr i)) :=
  (Presieve.isSheafFor_iff_generate _).mpr
    (hP.isSheafFor _ (generate_mem_frameTopology r hr hsup))

variable (T) in
/-- **The topology of territories is the canonical topology of `T`.** A sieve
covers `p` exactly when every representable presheaf `Hom(-, s)` satisfies the
sheaf condition for it, i.e. exactly when `p` is the envelope of its members. -/
theorem frameTopology_eq_canonical : frameTopology T = Sheaf.canonicalTopology T := by
  apply le_antisymm
  · -- Every representable `Hom(-, s)` is a sheaf: a matching family of maps
    -- `q ⟶ s` over a territory of `p` says `q ≤ s` for all `q`, so `p ≤ s`.
    have : (frameTopology T).Subcanonical :=
      GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun s p S hS x _ =>
        ⟨homOfLE ((show p ≤ _ from hS).trans
            (sSup_le fun q ⟨f, hf⟩ => leOfHom (x f hf : q ⟶ s))),
          fun _ _ _ => Subsingleton.elim (α := _ ⟶ s) _ _,
          fun _ _ => Subsingleton.elim (α := p ⟶ s) _ _⟩
    exact GrothendieckTopology.le_canonical _
  · -- A canonical cover `S` of `p` is a sheaf-cover for `Hom(-, ΣS)`; gluing the
    -- inclusions `q ⟶ ΣS` gives `p ⟶ ΣS`, i.e. `p ≤ ΣS`.
    rw [GrothendieckTopology.le_def]
    intro p S hS
    obtain ⟨t, -, -⟩ := Sheaf.isSheaf_yoneda_obj (sSup {q | ∃ f : q ⟶ p, S.arrows f}) S hS
      (fun q f hf => homOfLE (le_sSup ⟨f, hf⟩))
      (fun _ _ Z _ _ _ _ _ _ _ => Subsingleton.elim (α := Z ⟶ _) _ _)
    exact leOfHom t

/-! ## From Mathlib sheaves to elementary sheaves and back -/

namespace FrameSheaf

/-- A Mathlib sheaf of sets on `(T, frameTopology T)`, read as an elementary
`FrameSheaf`: sections over `p` are `G(p)`, restriction is `G` applied to
`q ≤ p`. -/
def ofSheaf (G : Sheaf (frameTopology T) (Type u)) : FrameSheaf T where
  F p := G.obj.obj (op p)
  res h s := G.obj.map (homOfLE h).op s
  res_refl {p} s := by
    have e : (homOfLE (le_refl p)).op = 𝟙 (op p) := rfl
    rw [e, Functor.map_id_apply]
  res_res hqp hrq s := by
    rw [← Functor.map_comp_apply]
    rfl
  ext r hr hsup s s' h := by
    refine (isSheafFor_ofArrows G.property r hr hsup.ge).isSeparatedFor.ext ?_
    rintro _ _ ⟨i⟩
    exact h i
  glue r s hs := by
    have hP := isSheafFor_ofArrows G.property r (le_iSup r) le_rfl
    rw [Presieve.isSheafFor_arrows_iff] at hP
    obtain ⟨t, ht, -⟩ := hP s (by
      intro i j Z gi gj _
      have hZ : Z ≤ r i ⊓ r j := le_inf (leOfHom gi) (leOfHom gj)
      have e₁ : gi = homOfLE hZ ≫ homOfLE inf_le_left := Subsingleton.elim _ _
      have e₂ : gj = homOfLE hZ ≫ homOfLE inf_le_right := Subsingleton.elim _ _
      rw [e₁, e₂, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact congrArg (fun x => G.obj.map (homOfLE hZ).op x) (hs i j))
    exact ⟨t, ht⟩

variable (S : FrameSheaf T)

/-- The presheaf `Tᵒᵖ ⥤ Type u` of an elementary sheaf. -/
def toPresheaf : Tᵒᵖ ⥤ Type u where
  obj p := S.F p.unop
  map f := ↾(S.res (leOfHom f.unop))
  map_id _ := ConcreteCategory.hom_ext _ _ fun s => S.res_refl s
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun s => (S.res_res _ _ s).symm

theorem toPresheaf_map_apply {p q : Tᵒᵖ} (f : p ⟶ q) (s : S.F p.unop) :
    S.toPresheaf.map f s = S.res (leOfHom f.unop) s := rfl

/-- An elementary sheaf is a sheaf for the topology of territories. -/
theorem isSheaf : Presheaf.IsSheaf (frameTopology T) S.toPresheaf := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro p R hR
  obtain ⟨ι, Y, f, hRf⟩ := Presieve.exists_eq_ofArrows R.arrows
  rw [hRf, Presieve.isSheafFor_arrows_iff]
  intro x hx
  have hY : ∀ i, Y i ≤ p := fun i => leOfHom (f i)
  have hsup : (⨆ i, Y i) = p := by
    refine le_antisymm (iSup_le hY) ((show p ≤ _ from hR).trans (sSup_le ?_))
    rintro q ⟨g, hg⟩
    rw [hRf] at hg
    obtain ⟨i, rfl, -⟩ := Presieve.ofArrows_surj f g hg
    exact le_iSup Y i
  obtain ⟨g, hg⟩ := S.glue Y x (fun i j =>
    hx i j (Y i ⊓ Y j) (homOfLE inf_le_left) (homOfLE inf_le_right) (Subsingleton.elim _ _))
  refine ⟨S.res hsup.ge g, fun i => ?_, fun t ht => ?_⟩
  · rw [toPresheaf_map_apply, S.res_res]
    exact hg i
  · apply S.ext Y hY hsup
    intro i
    rw [S.res_res]
    exact (ht i).trans (hg i).symm

/-- An elementary sheaf as an object of Mathlib's category of sheaves. -/
def toSheaf : Sheaf (frameTopology T) (Type u) := ⟨S.toPresheaf, S.isSheaf⟩

end FrameSheaf

end LogicsOfWorlds
