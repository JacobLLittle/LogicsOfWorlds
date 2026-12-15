import LogicsOfWorlds.WorldLogic

/-!
# The quantifiers of a world

Badiou reads the two quantifiers in the transcendental (Book II, Section 1,
§§3–4, pp. 178–181). The values of a predicate at the constants of the
language form a set `A_P ⊆ T`; "the value of 'there exists an x such that
P(x)' is ΣA_P" (p. 179), its envelope, and "the truth-value of ∀x P(x) is set
by ΠA_P" (p. 181), its counter-envelope (greatest lower bound).

In the topos of a world (`WorldTopos.lean`) the quantifiers are the adjoints
of substitution. For a morphism `f : G ⟶ H`, pulling subobjects of `H` back
along `f` has a left adjoint `∃_f` (the image) and a right adjoint `∀_f`. This
file computes both on truth maps (`WorldLogic.lean`), then takes `f` to be the
map from an object to the terminal object, where "for all `x`" and "there
exists an `x`" range over the object and the answer is a degree of `T`.

## Main results

* `TruthMap.existsMap`, `TruthMap.existsMap_le_iff`: `∃_f φ` takes at a
  section `y` the envelope of the values of `φ` on everything `f` sends into
  `y`; it is left adjoint to substitution `TruthMap.precomp`.
* `chiMap_pullback`, `chiMap_exists`: substitution of truth maps is Mathlib's
  pullback of subobjects, and Mathlib's image of subobjects
  (`Subobject.exists`) has the truth map `∃_f`.
* `TruthMap.forallMap`, `TruthMap.le_forallMap_iff`, `subobjectForall`,
  `pullback_forall_gc`: `∀_f φ` takes at `y` over `p` the value
  `p ∩ Π (s ⇒ φ(x))`, over the sections `x` over `s` that `f` sends into `y`;
  it is right adjoint to substitution and to pullback.
* `existsGlobal`, `forallGlobal`: quantifying over a whole sheaf, `∃x φ(x)`
  has the value `Σ_x φ(x)` (Badiou's envelope) and `∀x φ(x)` the value
  `Π_x (Ex ⇒ φ(x))`, where `Ex` is the degree over which `x` lives.
* `iInf_val_eq_bot`: the plain counter-envelope `Π_x φ(x)` is always `µ`.
* For an object `(A, Id)` under the postulate of materialism:
  `Appearing.propertyEquiv` (the maps from the object to the truth values are
  exactly the degree assignments `P(a) ≤ Ea` with `P(a) ∩ Id(a, b) ≤ P(b)`),
  `Appearing.existsGlobal_property` (`∃` is `Σ_a P(a)`, as on p. 179),
  `Appearing.forallGlobal_property` (`∀` is `Π_a (Ea ⇒ P(a))`) and
  `Appearing.iInf_eq_bot_of_le_E` (Badiou's `Π_a P(a)` is `µ` for every such
  `P`: the inexistent of the object is a constant at which every property is
  absolutely false).
-/

universe u

open CategoryTheory Opposite Limits

namespace LogicsOfWorlds

variable {T : Type u} [Order.Frame T]

/-! ## Restriction -/

section Restriction

variable (F : Sheaf (frameTopology T) (Type u))

/-- Restricting to `q` and then to `r` is restricting to `r`. -/
theorem sheaf_map_map {p q r : T} (h₁ : q ≤ p) (h₂ : r ≤ q) (x : F.obj.obj (op p)) :
    F.obj.map (homOfLE h₂).op (F.obj.map (homOfLE h₁).op x) =
      F.obj.map (homOfLE (h₂.trans h₁)).op x := by
  rw [← Functor.map_comp_apply]
  rfl

/-- Restricting to the whole region changes nothing. -/
theorem sheaf_map_self {p : T} (x : F.obj.obj (op p)) :
    F.obj.map (homOfLE (le_refl p)).op x = x := by
  rw [show (homOfLE (le_refl p)).op = 𝟙 (op p) from rfl, Functor.map_id_apply]

end Restriction

namespace TruthMap

variable {G H : Sheaf (frameTopology T) (Type u)}

/-! ## Substitution -/

/-- **Substitution**: a truth map on `H` read on `G` through `f : G ⟶ H`,
`x ↦ ψ(f x)`. -/
def precomp (f : G ⟶ H) (ψ : TruthMap H) : TruthMap G := (f ≫ ψ.toHom : G ⟶ _)

@[simp]
theorem precomp_val (f : G ⟶ H) (ψ : TruthMap H) {p : T} (x : G.obj.obj (op p)) :
    (precomp f ψ).val x = ψ.val (f.hom.app (op p) x) := rfl

theorem precomp_mono (f : G ⟶ H) : Monotone (precomp f) := fun _ _ h p _ => h p _

/-! ## The existential quantifier -/

/-- The values of `φ` on the sections of `G` that `f` sends into the section
`y`, that is, onto a restriction of `y`. -/
def fibreValues (f : G ⟶ H) (φ : TruthMap G) {p : T} (y : H.obj.obj (op p)) : Set T :=
  {t | ∃ (r : T) (h : r ≤ p) (x : G.obj.obj (op r)),
    f.hom.app (op r) x = H.obj.map (homOfLE h).op y ∧ φ.val x = t}

/-- The value of `∃_f φ` at `y`: the envelope of `fibreValues`. -/
def existsVal (f : G ⟶ H) (φ : TruthMap G) {p : T} (y : H.obj.obj (op p)) : T :=
  sSup (fibreValues f φ y)

theorem le_existsVal (f : G ⟶ H) (φ : TruthMap G) {p r : T} (h : r ≤ p)
    (y : H.obj.obj (op p)) (x : G.obj.obj (op r))
    (hx : f.hom.app (op r) x = H.obj.map (homOfLE h).op y) : φ.val x ≤ existsVal f φ y :=
  le_sSup ⟨r, h, x, hx, rfl⟩

theorem existsVal_le (f : G ⟶ H) (φ : TruthMap G) {p : T} (y : H.obj.obj (op p)) :
    existsVal f φ y ≤ p := by
  refine sSup_le ?_
  rintro _ ⟨r, h, x, -, rfl⟩
  exact (φ.val_le x).trans h

theorem existsVal_res (f : G ⟶ H) (φ : TruthMap G) {p s : T} (hs : s ≤ p)
    (y : H.obj.obj (op p)) :
    existsVal f φ (H.obj.map (homOfLE hs).op y) = existsVal f φ y ⊓ s := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨r, h, x, hx, rfl⟩
    exact le_inf (le_existsVal f φ (h.trans hs) y x (hx.trans (sheaf_map_map H hs h y)))
      ((φ.val_le x).trans h)
  · rw [existsVal, sSup_inf_eq]
    refine iSup₂_le ?_
    rintro _ ⟨r, h, x, hx, rfl⟩
    have e : φ.val (G.obj.map (homOfLE (inf_le_left : r ⊓ s ≤ r)).op x) = φ.val x ⊓ s := by
      rw [val_res, ← inf_assoc, inf_eq_left.mpr (φ.val_le x)]
    rw [← e]
    refine le_existsVal f φ inf_le_right _ _ ?_
    rw [NatTrans.naturality_apply, hx, sheaf_map_map, sheaf_map_map]

/-- **The existential quantifier along `f`**, `∃_f`. -/
def existsMap (f : G ⟶ H) (φ : TruthMap G) : TruthMap H :=
  mk (fun _ y => existsVal f φ y) (fun _ y => existsVal_le f φ y)
    (fun _ _ h y => existsVal_res f φ h y)

@[simp]
theorem existsMap_val (f : G ⟶ H) (φ : TruthMap G) {p : T} (y : H.obj.obj (op p)) :
    (existsMap f φ).val y = existsVal f φ y := rfl

/-- **`∃_f` is left adjoint to substitution.** -/
theorem existsMap_le_iff {f : G ⟶ H} {φ : TruthMap G} {ψ : TruthMap H} :
    existsMap f φ ≤ ψ ↔ φ ≤ precomp f ψ := by
  constructor
  · intro hle p x
    exact (le_existsVal f φ le_rfl (f.hom.app (op p) x) x (sheaf_map_self H _).symm).trans
      (hle p _)
  · intro hle p y
    refine sSup_le ?_
    rintro _ ⟨r, h, x, hx, rfl⟩
    calc φ.val x ≤ ψ.val (f.hom.app (op r) x) := hle r x
      _ = ψ.val y ⊓ r := by rw [hx, val_res]
      _ ≤ ψ.val y := inf_le_left

theorem existsMap_gc (f : G ⟶ H) : GaloisConnection (existsMap f) (precomp f) :=
  fun _ _ => existsMap_le_iff

/-! ## The universal quantifier -/

/-- The dependences `s ⇒ φ(x)`, for the sections `x` over `s` that `f` sends
into the section `y`. -/
def fibreDependences (f : G ⟶ H) (φ : TruthMap G) {p : T} (y : H.obj.obj (op p)) : Set T :=
  {t | ∃ (s : T) (h : s ≤ p) (x : G.obj.obj (op s)),
    f.hom.app (op s) x = H.obj.map (homOfLE h).op y ∧ (s ⇨ φ.val x) = t}

/-- The value of `∀_f φ` at `y` over `p`: `p ∩ Π fibreDependences`. -/
def forallVal (f : G ⟶ H) (φ : TruthMap G) {p : T} (y : H.obj.obj (op p)) : T :=
  p ⊓ sInf (fibreDependences f φ y)

theorem forallVal_le_himp (f : G ⟶ H) (φ : TruthMap G) {p s : T} (h : s ≤ p)
    (y : H.obj.obj (op p)) (x : G.obj.obj (op s))
    (hx : f.hom.app (op s) x = H.obj.map (homOfLE h).op y) :
    forallVal f φ y ≤ (s ⇨ φ.val x) :=
  inf_le_right.trans (sInf_le ⟨s, h, x, hx, rfl⟩)

theorem forallVal_res (f : G ⟶ H) (φ : TruthMap G) {p r : T} (hr : r ≤ p)
    (y : H.obj.obj (op p)) :
    forallVal f φ (H.obj.map (homOfLE hr).op y) = forallVal f φ y ⊓ r := by
  apply le_antisymm
  · refine le_inf (le_inf (inf_le_left.trans hr) (le_sInf ?_)) inf_le_left
    rintro _ ⟨s, h, x, hx, rfl⟩
    rw [le_himp_iff]
    -- Restrict `x` to `s ∩ r`: it lies over the restriction of `y` to `r`.
    have hx' : f.hom.app (op (s ⊓ r)) (G.obj.map (homOfLE (inf_le_left : s ⊓ r ≤ s)).op x) =
        H.obj.map (homOfLE (inf_le_right : s ⊓ r ≤ r)).op (H.obj.map (homOfLE hr).op y) := by
      rw [NatTrans.naturality_apply, hx, sheaf_map_map, sheaf_map_map]
    have hv := φ.val_res (inf_le_left : s ⊓ r ≤ s) x
    calc forallVal f φ (H.obj.map (homOfLE hr).op y) ⊓ s
        ≤ (s ⊓ r) ⊓ (s ⊓ r ⇨ φ.val (G.obj.map (homOfLE (inf_le_left : s ⊓ r ≤ s)).op x)) :=
          le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
            (inf_le_left.trans (forallVal_le_himp f φ inf_le_right _ _ hx'))
      _ ≤ φ.val (G.obj.map (homOfLE (inf_le_left : s ⊓ r ≤ s)).op x) := inf_himp_le
      _ ≤ φ.val x := hv.le.trans inf_le_left
  · refine le_inf inf_le_right (le_sInf ?_)
    rintro _ ⟨s, h, x, hx, rfl⟩
    exact inf_le_left.trans
      (forallVal_le_himp f φ (h.trans hr) y x (hx.trans (sheaf_map_map H hr h y)))

/-- **The universal quantifier along `f`**, `∀_f`. -/
def forallMap (f : G ⟶ H) (φ : TruthMap G) : TruthMap H :=
  mk (fun _ y => forallVal f φ y) (fun _ _ => inf_le_left)
    (fun _ _ h y => forallVal_res f φ h y)

@[simp]
theorem forallMap_val (f : G ⟶ H) (φ : TruthMap G) {p : T} (y : H.obj.obj (op p)) :
    (forallMap f φ).val y = forallVal f φ y := rfl

/-- **`∀_f` is right adjoint to substitution.** -/
theorem le_forallMap_iff {f : G ⟶ H} {φ : TruthMap G} {ψ : TruthMap H} :
    ψ ≤ forallMap f φ ↔ precomp f ψ ≤ φ := by
  constructor
  · intro hle p x
    calc ψ.val (f.hom.app (op p) x) ≤ p ⊓ (p ⇨ φ.val x) :=
          le_inf (ψ.val_le _) ((hle p _).trans
            (forallVal_le_himp f φ le_rfl _ x (sheaf_map_self H _).symm))
      _ ≤ φ.val x := inf_himp_le
  · intro hle p y
    refine le_inf (ψ.val_le y) (le_sInf ?_)
    rintro _ ⟨s, h, x, hx, rfl⟩
    rw [le_himp_iff, ← ψ.val_res h y, ← hx]
    exact hle s x

theorem precomp_forallMap_gc (f : G ⟶ H) : GaloisConnection (precomp f) (forallMap f) :=
  fun _ _ => le_forallMap_iff.symm

end TruthMap

/-! ## The quantifiers on subobjects -/

variable {G H : Sheaf (frameTopology T) (Type u)}

theorem chiMap_le_chiMap_iff {A B : Subobject G} : chiMap A ≤ chiMap B ↔ A ≤ B :=
  ⟨le_of_chiMap_le, chiMap_mono⟩

/-- **Substitution is pullback**: the truth map of the pullback of `B` along
`f` is the truth map of `B` read through `f`. -/
theorem chiMap_pullback (f : G ⟶ H) (B : Subobject H) :
    chiMap ((Subobject.pullback f).obj B) = TruthMap.precomp f (chiMap B) :=
  ((transcendentalClassifier (T := T)).representableBy.comp_homEquiv_symm B f).symm

/-- **The image is `∃_f`**: Mathlib's image of a subobject along `f`
(`Subobject.exists`, left adjoint to pullback) has the truth map `∃_f`. -/
theorem chiMap_exists (f : G ⟶ H) (A : Subobject G) :
    chiMap ((Subobject.exists f).obj A) = TruthMap.existsMap f (chiMap A) := by
  have key : ∀ B : Subobject H, chiMap ((Subobject.exists f).obj A) ≤ chiMap B ↔
      TruthMap.existsMap f (chiMap A) ≤ chiMap B := fun B => by
    rw [TruthMap.existsMap_le_iff, ← chiMap_pullback, chiMap_le_chiMap_iff,
      chiMap_le_chiMap_iff]
    exact (Subobject.existsPullbackAdj f).gc A B
  refine le_antisymm ?_ ((key _).mp le_rfl)
  obtain ⟨B, hB⟩ := (subobjectOrderIso H).surjective (TruthMap.existsMap f (chiMap A))
  rw [subobjectOrderIso_apply] at hB
  exact ((key B).mpr hB.ge).trans hB.le

/-- **Universal quantification of subobjects** along `f`. -/
noncomputable def subobjectForall (f : G ⟶ H) (A : Subobject G) : Subobject H :=
  (subobjectOrderIso H).symm (TruthMap.forallMap f (chiMap A))

theorem chiMap_subobjectForall (f : G ⟶ H) (A : Subobject G) :
    chiMap (subobjectForall f A) = TruthMap.forallMap f (chiMap A) :=
  (subobjectOrderIso H).apply_symm_apply _

/-- **`∀_f` is right adjoint to pullback.** -/
theorem le_subobjectForall_iff {f : G ⟶ H} {A : Subobject G} {B : Subobject H} :
    B ≤ subobjectForall f A ↔ (Subobject.pullback f).obj B ≤ A := by
  rw [← chiMap_le_chiMap_iff, chiMap_subobjectForall, TruthMap.le_forallMap_iff,
    ← chiMap_pullback, chiMap_le_chiMap_iff]

theorem pullback_forall_gc (f : G ⟶ H) :
    GaloisConnection (Subobject.pullback f).obj (subobjectForall f) :=
  fun _ _ => le_subobjectForall_iff.symm

/-! ## Quantifying over a whole object -/

/-- The unique morphism to the terminal sheaf. -/
def toTerminal (G : Sheaf (frameTopology T) (Type u)) :
    G ⟶ Sheaf.terminal (frameTopology T) Types.isTerminalPUnit :=
  (Sheaf.isTerminalTerminal (frameTopology T) Types.isTerminalPUnit).from G

/-- The point of the terminal sheaf over `p`. -/
def terminalPt (p : T) : (Sheaf.terminal (frameTopology T) Types.isTerminalPUnit).obj.obj (op p) :=
  PUnit.unit

/-- The degree of a subobject of `1` is the value of its truth map at the
point over `M`. -/
theorem subobjectTerminalEquiv_apply
    (X : Subobject (Sheaf.terminal (frameTopology T) Types.isTerminalPUnit)) :
    subobjectTerminalEquiv X = (chiMap X).val (terminalPt ⊤) := rfl

/-- **"There exists an `x` such that `P(x)`" has the value `Σ_x P(x)`**
(p. 179): the image of `A` in the terminal object has as its degree the
envelope of the values of `A` at all sections. -/
theorem existsGlobal (A : Subobject G) :
    subobjectTerminalEquiv ((Subobject.exists (toTerminal G)).obj A) =
      ⨆ (r : T) (x : G.obj.obj (op r)), (chiMap A).val x := by
  rw [subobjectTerminalEquiv_apply, chiMap_exists, TruthMap.existsMap_val]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨r, -, x, -, rfl⟩
    exact le_iSup₂_of_le r x le_rfl
  · exact iSup₂_le fun r x => TruthMap.le_existsVal _ _ le_top _ x rfl

/-- **"For every `x`, `P(x)`" has the value `Π_x (Ex ⇒ P(x))`**, where `Ex` is
the degree over which the section `x` lives. -/
theorem forallGlobal (A : Subobject G) :
    subobjectTerminalEquiv (subobjectForall (toTerminal G) A) =
      ⨅ (r : T) (x : G.obj.obj (op r)), (r ⇨ (chiMap A).val x) := by
  rw [subobjectTerminalEquiv_apply, chiMap_subobjectForall, TruthMap.forallMap_val,
    TruthMap.forallVal, top_inf_eq]
  apply le_antisymm
  · exact le_iInf₂ fun r x => sInf_le ⟨r, le_top, x, rfl, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨r, -, x, -, rfl⟩
    exact le_trans (iInf_le _ r) (iInf_le _ x)

/-- Every sheaf has a section over `µ`: the empty family glues. -/
noncomputable def botSection (G : Sheaf (frameTopology T) (Type u)) : G.obj.obj (op ⊥) :=
  (Sheaf.isTerminalOfBotCover G ⊥ (mem_frameTopology.mpr bot_le)).from PUnit PUnit.unit

/-- **The plain counter-envelope is `µ`.** Taking the greatest lower bound of
the values of a truth map over all sections, as the counter-envelope `ΠA_P`
does on p. 181, gives the minimum whatever the truth map: the section over `µ`
is a constant at which everything has the value `µ`. -/
theorem iInf_val_eq_bot (φ : TruthMap G) : ⨅ (r : T) (x : G.obj.obj (op r)), φ.val x = ⊥ :=
  le_bot_iff.mp ((iInf₂_le ⊥ (botSection G)).trans (φ.val_le _))

/-! ## The constants are the elements of an object -/

namespace Appearing

variable {A : Type u} (W : Appearing T A)

/-- The section of the sheaf of atoms that an element `a` prescribes: the
atom `Id(a, -)`, over the existence `Ea`. -/
def eltSection (a : A) : W.atomSheaf.obj.obj (op (W.E a)) :=
  ⟨W.atomOf a, W.atomOf_mem_Sec a⟩

/-- The degree to which the element `a` has the property `φ`: Badiou's
`P(a)`. -/
def eltVal (φ : TruthMap W.atomSheaf) (a : A) : T := φ.val (W.eltSection a)

theorem eltVal_le_E (φ : TruthMap W.atomSheaf) (a : A) : W.eltVal φ a ≤ W.E a :=
  φ.val_le _

/-- A truth map takes the same value at two sections with the same atom. -/
theorem val_congr (φ : TruthMap W.atomSheaf) {p p' : T} (x : W.atomSheaf.obj.obj (op p))
    (x' : W.atomSheaf.obj.obj (op p')) (h : x.val = x'.val) : φ.val x = φ.val x' := by
  have hp : p = p' := by
    have h₁ : extent x.val = p := x.property.2
    have h₂ : extent x'.val = p' := x'.property.2
    rw [← h₁, ← h₂, h]
  subst hp
  exact congrArg φ.val (Subtype.ext h)

/-- **Properties respect identity**: `P(a) ∩ Id(a, b) = P(b) ∩ Id(a, b)`. -/
theorem eltVal_inf_Id (φ : TruthMap W.atomSheaf) (a b : A) :
    W.eltVal φ a ⊓ W.Id a b = W.eltVal φ b ⊓ W.Id a b := by
  rw [eltVal, eltVal, ← φ.val_res (W.Id_le_E_left a b), ← φ.val_res (W.Id_le_E_right a b)]
  refine W.val_congr φ _ _ (funext fun x => ?_)
  change W.Id a x ⊓ W.Id a b = W.Id b x ⊓ W.Id a b
  apply le_antisymm
  · refine le_inf ?_ inf_le_right
    calc W.Id a x ⊓ W.Id a b = W.Id b a ⊓ W.Id a x := by rw [W.symm b a, inf_comm]
      _ ≤ W.Id b x := W.trans b a x
  · exact le_inf ((inf_comm _ _).le.trans (W.trans a b x)) inf_le_right

/-- The property given by a degree assignment that respects identity: at the
atom `α`, the value `Σ_x (α(x) ∩ P(x))`. -/
def ofPredicate (P : A → T) : TruthMap W.atomSheaf :=
  TruthMap.mk (fun _ α => ⨆ x, α.val x ⊓ P x)
    (fun _ α => iSup_le fun x => inf_le_left.trans ((le_extent α.val x).trans α.property.2.le))
    (fun _ _ _ α => by
      change (⨆ x, α.val x ⊓ _ ⊓ P x) = (⨆ x, α.val x ⊓ P x) ⊓ _
      rw [iSup_inf_eq]
      exact iSup_congr fun x => inf_right_comm _ _ _)

theorem eltVal_ofPredicate {P : A → T} (hE : ∀ a, P a ≤ W.E a)
    (hId : ∀ a b, P a ⊓ W.Id a b ≤ P b) (a : A) : W.eltVal (W.ofPredicate P) a = P a := by
  change (⨆ x, W.Id a x ⊓ P x) = P a
  apply le_antisymm
  · refine iSup_le fun x => ?_
    calc W.Id a x ⊓ P x = P x ⊓ W.Id x a := by rw [inf_comm, W.symm a x]
      _ ≤ P a := hId x a
  · exact le_iSup_of_le a (le_inf (hE a) le_rfl)

/-- The properties of the elements of an object: degree assignments bounded
by existence that respect identity. -/
def Property : Type u :=
  {P : A → T // (∀ a, P a ≤ W.E a) ∧ ∀ a b, P a ⊓ W.Id a b ≤ P b}

/-- **The maps from an object to the truth values are its properties.**
Under the postulate of materialism, a truth map on the sheaf of atoms is the
same thing as a degree `P(a) ≤ Ea` for each element, with
`P(a) ∩ Id(a, b) ≤ P(b)`. -/
noncomputable def propertyEquiv (hM : W.Materialist) : TruthMap W.atomSheaf ≃ W.Property where
  toFun φ := ⟨W.eltVal φ, W.eltVal_le_E φ, fun a b => by
    rw [eltVal_inf_Id]
    exact inf_le_left⟩
  invFun P := W.ofPredicate P.val
  left_inv φ := TruthMap.ext fun p α => by
    obtain ⟨a, ha⟩ := hM α.val α.property.1
    refine (W.val_congr _ α (W.eltSection a) ha).trans ?_
    refine (W.eltVal_ofPredicate (W.eltVal_le_E φ) (fun a b => ?_) a).trans
      (W.val_congr φ α (W.eltSection a) ha).symm
    rw [eltVal_inf_Id]
    exact inf_le_left
  right_inv P := Subtype.ext (funext (W.eltVal_ofPredicate P.property.1 P.property.2))

/-- Under the postulate, each section is the section of an element. -/
theorem exists_eltSection (hM : W.Materialist) {r : T} (x : W.atomSheaf.obj.obj (op r)) :
    ∃ a, r = W.E a ∧ x.val = W.atomOf a := by
  obtain ⟨a, ha⟩ := hM x.val x.property.1
  have hr : extent x.val = r := x.property.2
  exact ⟨a, by rw [← hr, ha, W.extent_atomOf], ha⟩

/-- **∃ over an object** (p. 179): "there exists an `x` such that `P(x)`" has
the value `Σ_a P(a)`, the envelope of the values at the elements. -/
theorem existsGlobal_eltVal (hM : W.Materialist) (B : Subobject W.atomSheaf) :
    subobjectTerminalEquiv ((Subobject.exists (toTerminal W.atomSheaf)).obj B) =
      ⨆ a, W.eltVal (chiMap B) a := by
  rw [existsGlobal]
  apply le_antisymm
  · refine iSup₂_le fun r x => ?_
    obtain ⟨a, -, ha⟩ := W.exists_eltSection hM x
    exact (W.val_congr _ x (W.eltSection a) ha).le.trans (le_iSup_of_le a le_rfl)
  · exact iSup_le fun a => le_iSup₂_of_le (W.E a) (W.eltSection a) le_rfl

/-- **∀ over an object**: "for every `x`, `P(x)`" has the value
`Π_a (Ea ⇒ P(a))`. -/
theorem forallGlobal_eltVal (hM : W.Materialist) (B : Subobject W.atomSheaf) :
    subobjectTerminalEquiv (subobjectForall (toTerminal W.atomSheaf) B) =
      ⨅ a, (W.E a ⇨ W.eltVal (chiMap B) a) := by
  rw [forallGlobal]
  apply le_antisymm
  · exact le_iInf fun a => le_trans (iInf_le _ (W.E a)) (iInf_le _ (W.eltSection a))
  · refine le_iInf₂ fun r x => ?_
    obtain ⟨a, hr, ha⟩ := W.exists_eltSection hM x
    refine (iInf_le _ a).trans (le_of_eq ?_)
    rw [← hr, eltVal, W.val_congr _ x (W.eltSection a) ha]

/-- The subobject of the sheaf of atoms that a property defines. -/
noncomputable def propertySubobject (hM : W.Materialist) (P : W.Property) :
    Subobject W.atomSheaf :=
  (subobjectOrderIso W.atomSheaf).symm ((W.propertyEquiv hM).symm P)

theorem eltVal_propertySubobject (hM : W.Materialist) (P : W.Property) (a : A) :
    W.eltVal (chiMap (W.propertySubobject hM P)) a = P.val a := by
  rw [propertySubobject, ← subobjectOrderIso_apply, OrderIso.apply_symm_apply]
  exact congrFun (congrArg Subtype.val ((W.propertyEquiv hM).apply_symm_apply P)) a

/-- **"There exists an `x` such that `P(x)`" is `Σ_a P(a)`** (p. 179), for
every property of the elements of an object. -/
theorem existsGlobal_property (hM : W.Materialist) (P : W.Property) :
    subobjectTerminalEquiv
        ((Subobject.exists (toTerminal W.atomSheaf)).obj (W.propertySubobject hM P)) =
      ⨆ a, P.val a := by
  rw [W.existsGlobal_eltVal hM]
  exact iSup_congr (W.eltVal_propertySubobject hM P)

/-- **"For every `x`, `P(x)`" is `Π_a (Ea ⇒ P(a))`**, for every property of
the elements of an object. -/
theorem forallGlobal_property (hM : W.Materialist) (P : W.Property) :
    subobjectTerminalEquiv (subobjectForall (toTerminal W.atomSheaf) (W.propertySubobject hM P)) =
      ⨅ a, (W.E a ⇨ P.val a) := by
  rw [W.forallGlobal_eltVal hM]
  exact iInf_congr fun a => by rw [W.eltVal_propertySubobject hM P]

/-- **Badiou's counter-envelope is `µ` for every property of an object.**
Under the postulate there is an inexistent `z` (`Ez = µ`), and a degree
bounded by existence is `µ` there, so `Π_a P(a) = µ`. -/
theorem iInf_eq_bot_of_le_E (hM : W.Materialist) (P : A → T) (hP : ∀ a, P a ≤ W.E a) :
    ⨅ a, P a = ⊥ := by
  obtain ⟨z, hz⟩ := W.exists_inexistent hM
  exact le_bot_iff.mp ((iInf_le _ z).trans ((hP z).trans hz.le))

/-- The same, for Badiou's reading `ΠA_P` of "for every `x`, `P(x)`" applied
to a property: it is always `µ`, while the topos value `Π_a (Ea ⇒ P(a))`
(`forallGlobal_property`) is `M` for the property "`x` exists". -/
theorem iInf_property_eq_bot (hM : W.Materialist) (P : W.Property) : ⨅ a, P.val a = ⊥ :=
  W.iInf_eq_bot_of_le_E hM P.val P.property.1

/-- Existence itself is a property: `Ea ∩ Id(a, b) ≤ Eb`. -/
def existence : W.Property :=
  ⟨W.E, fun _ => le_rfl, fun a b => inf_le_right.trans (W.Id_le_E_right a b)⟩

/-- **"Everything exists" is absolutely true in the topos.** -/
theorem forallGlobal_existence (hM : W.Materialist) :
    subobjectTerminalEquiv
        (subobjectForall (toTerminal W.atomSheaf) (W.propertySubobject hM W.existence)) = ⊤ := by
  rw [W.forallGlobal_property hM]
  exact iInf_eq_top.mpr fun a => himp_self

end Appearing

end LogicsOfWorlds
