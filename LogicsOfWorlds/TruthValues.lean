import LogicsOfWorlds.WorldTopos

/-!
# The object of truth values of a world is its transcendental

Badiou opens the section "Greater Logic and Ordinary Logic" with the claim
that "for a given world, logic in its usual sense [...] receives its
truth-values and the meaning of its operators from the transcendental of that
world alone" (*Logics of Worlds*, p. 173).

`WorldTopos.lean` showed that a world, taken up to atoms, is the topos of
sheaves on its transcendental `T`. A topos carries its own logic, and that
logic has an object of truth values: the **subobject classifier** `Ω`, the
object whose maps `X ⟶ Ω` are exactly the subobjects of `X`. Mathlib builds
it for any site as the sheaf of *closed sieves* (`Sheaf.Ω`). This file
computes it for the site of territories and finds Badiou's transcendental:

* `transcendentalSheaf T`: the sheaf `p ↦ {q | q ≤ p}` of degrees below `p`,
  restricted by conjunction `q ↦ q ∩ r`;
* `closedSieveEquiv`: a sieve on `p` is closed for the topology of territories
  exactly when it consists of the degrees below a single degree `q ≤ p`, its
  envelope;
* `omegaIso`: Mathlib's `Ω` is isomorphic to the transcendental sheaf, and the
  map `truth : 1 ⟶ Ω` becomes "the maximum": over `p` it picks `p` itself
  (`truth_comp_omegaIso`);
* `transcendentalClassifier`: so the transcendental sheaf **is** a subobject
  classifier of `Sh(T)`. The characteristic map of a subsheaf `F ⊆ G` sends
  a section `x` of `G` over `p` to the largest degree to which `x` lies in
  `F` (`le_χ_iff`); the value is the maximum `p` exactly when `x` lies in `F`
  (`χ_eq_top_iff`); and the truth value of membership in an intersection is
  the conjunction of the two truth values (`χ_inter`, Badiou's "the
  connector 'and' is represented by the conjunction", p. 175);
* `globalTruthValues`, `subobjectTerminalEquiv`: the global truth values of
  the topos, and its subobjects of the terminal object, are the degrees of
  `T`: truth values come "from the transcendental alone";
* `World.truthValues`, `World.truthClassifier`: back in Badiou's own terms,
  the object of truth values of the world is the object whose elements are
  the pairs `(p, q)` with `q ≤ p` (a degree `q` taken in the region `p`),
  whose existence is `p` (`transcendentalSheaf_E`), and whose identity is
  `Id((p, q), (p', q')) = p ∩ p' ∩ (q ⇒ q') ∩ (q' ⇒ q)`: two truth values are
  identical exactly as far as each depends on the other
  (`transcendentalSheaf_Id`). Its maximally existing elements are the
  degrees of `T`, identified by mutual dependence (`maximalTruthValues`,
  `Id_maximalTruthValues`);
* `dependenceAppearing`: the bare transcendental `(T, ⇔)`, every degree
  existing maximally, is an `Ω`-set but not an object in Badiou's sense
  once `T` has two degrees: the null atom is prescribed by nothing, since
  nothing in it inexists (`dependenceAppearing_not_materialist`). The
  postulate of materialism forces the localized degrees `(p, q)` in.

What is not formalized here: that disjunction, dependence and reverse are
likewise the internal union, implication and negation of the topos. That is
standard topos theory (the internal Heyting algebra of `Ω` in a localic
topos), but this file proves only the case of conjunction.
-/

universe u

open CategoryTheory Opposite Limits

namespace LogicsOfWorlds

variable {T : Type u} [Order.Frame T]

/-! ## The transcendental as a sheaf -/

variable (T) in
/-- **The transcendental as a sheaf**: over `p`, the degrees `q ≤ p`;
restriction to `r ≤ p` is conjunction with `r`. -/
def transcendentalSheaf : FrameSheaf T where
  F p := {q : T // q ≤ p}
  res {_ r} _ s := ⟨s.val ⊓ r, inf_le_right⟩
  res_refl s := Subtype.ext (inf_eq_left.mpr s.property)
  res_res _ hrq s := Subtype.ext (by
    change s.val ⊓ _ ⊓ _ = s.val ⊓ _
    rw [inf_assoc, inf_eq_right.mpr hrq])
  ext r _ hsup s s' h := by
    apply Subtype.ext
    have key : ∀ t : {q : T // q ≤ _}, t.val = ⨆ i, t.val ⊓ r i := fun t => by
      rw [← inf_iSup_eq, hsup, inf_eq_left.mpr t.property]
    rw [key s, key s']
    exact iSup_congr fun i => congrArg Subtype.val (h i)
  glue r s hs := by
    refine ⟨⟨⨆ i, (s i).val, iSup_mono fun i => (s i).property⟩, fun i => Subtype.ext ?_⟩
    change (⨆ j, (s j).val) ⊓ r i = (s i).val
    have hij : ∀ j, (s j).val ⊓ r i = (s i).val ⊓ r j := fun j => by
      have h := congrArg Subtype.val (hs i j)
      change (s i).val ⊓ (r i ⊓ r j) = (s j).val ⊓ (r i ⊓ r j) at h
      calc (s j).val ⊓ r i = (s j).val ⊓ (r i ⊓ r j) := by
            rw [inf_comm (r i), ← inf_assoc, inf_eq_left.mpr (s j).property]
        _ = (s i).val ⊓ (r i ⊓ r j) := h.symm
        _ = (s i).val ⊓ r j := by rw [← inf_assoc, inf_eq_left.mpr (s i).property]
    rw [iSup_inf_eq, iSup_congr hij, ← inf_iSup_eq]
    exact inf_eq_left.mpr ((s i).property.trans (le_iSup r i))

@[simp]
theorem transcendentalSheaf_res {p r : T} (h : r ≤ p) (s : (transcendentalSheaf T).F p) :
    ((transcendentalSheaf T).res h s).val = s.val ⊓ r := rfl

/-! ## Closed sieves are degrees -/

/-- The sieve on `p` of the degrees below `q`. -/
def degreeSieve (p q : T) : Sieve p where
  arrows r _ := r ≤ q
  downward_closed {_ _} _ hr g := (leOfHom g).trans hr

@[simp]
theorem degreeSieve_apply {p q r : T} (f : r ⟶ p) : degreeSieve p q f ↔ r ≤ q := Iff.rfl

/-- The **envelope** of a sieve: the join of its members. -/
def envelope {p : T} (S : Sieve p) : T := sSup {q | ∃ f : q ⟶ p, S.arrows f}

theorem envelope_le {p : T} (S : Sieve p) : envelope S ≤ p :=
  sSup_le fun _ ⟨f, _⟩ => leOfHom f

theorem le_envelope {p r : T} {S : Sieve p} {f : r ⟶ p} (h : S f) : r ≤ envelope S :=
  le_sSup ⟨f, h⟩

/-- A sieve covers `p` exactly when its envelope is `p`. -/
theorem mem_frameTopology_iff_envelope {p : T} {S : Sieve p} :
    S ∈ frameTopology T p ↔ envelope S = p :=
  ⟨fun h => le_antisymm (envelope_le S) h, fun h => h.ge⟩

theorem envelope_degreeSieve {p q : T} (hq : q ≤ p) : envelope (degreeSieve p q) = q :=
  le_antisymm (sSup_le fun _ ⟨_, h⟩ => h) (le_sSup ⟨homOfLE hq, le_rfl⟩)

/-- The degrees below `q` form a closed sieve. -/
theorem isClosed_degreeSieve (p q : T) : (frameTopology T).IsClosed (degreeSieve p q) :=
  fun r _ hf => (show r ≤ _ from hf).trans (sSup_le fun _ ⟨_, h⟩ => h)

/-- In a closed sieve `S`, an arrow `r ⟶ p` belongs to `S` exactly when `r`
lies below the envelope of `S`. This is where the frame law
`r ∩ Σ S = Σ (r ∩ s)` is used. -/
theorem mem_iff_of_isClosed {p : T} {S : Sieve p} (hS : (frameTopology T).IsClosed S)
    {r : T} (f : r ⟶ p) : S f ↔ r ≤ envelope S := by
  refine ⟨le_envelope, fun h => hS f ?_⟩
  change r ≤ sSup _
  calc r = r ⊓ envelope S := (inf_eq_left.mpr h).symm
    _ = ⨆ t ∈ {q | ∃ g : q ⟶ p, S.arrows g}, r ⊓ t := inf_sSup_eq
    _ ≤ _ := by
      refine iSup₂_le fun t ⟨g, hg⟩ => le_sSup ⟨homOfLE inf_le_left, ?_⟩
      change S.arrows (homOfLE inf_le_left ≫ f)
      have e : (homOfLE inf_le_left : r ⊓ t ⟶ r) ≫ f = homOfLE inf_le_right ≫ g :=
        Subsingleton.elim _ _
      rw [e]
      exact S.downward_closed hg _

/-- A closed sieve is the sieve of the degrees below its envelope. -/
theorem degreeSieve_envelope {p : T} {S : Sieve p} (hS : (frameTopology T).IsClosed S) :
    degreeSieve p (envelope S) = S :=
  Sieve.ext fun _ f => (mem_iff_of_isClosed hS f).symm

/-- **Closed sieves on `p` are the degrees below `p`.** -/
def closedSieveEquiv (p : T) :
    {q : T // q ≤ p} ≃ {S : Sieve p // (frameTopology T).IsClosed S} where
  toFun q := ⟨degreeSieve p q.val, isClosed_degreeSieve p q.val⟩
  invFun S := ⟨envelope S.val, envelope_le S.val⟩
  left_inv q := Subtype.ext (envelope_degreeSieve q.property)
  right_inv S := Subtype.ext (degreeSieve_envelope S.property)

/-! ## Mathlib's object of truth values is the transcendental -/

/-- **The transcendental sheaf is isomorphic to Mathlib's `Ω`**, the sheaf of
closed sieves: a degree `q ≤ p` goes to the sieve of degrees below `q`. -/
def transcendentalIso :
    (transcendentalSheaf T).toSheaf ≅ Sheaf.Ω (frameTopology T) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun p => (closedSieveEquiv p.unop).toIso)
    (fun {p p'} f => ConcreteCategory.hom_ext _ _ fun q => Subtype.ext (Sieve.ext fun r g => by
      change r ≤ q.val ⊓ p'.unop ↔ r ≤ q.val
      exact ⟨fun h => h.trans inf_le_left, fun h => le_inf h (leOfHom g)⟩)))

/-- The inverse direction: a closed sieve goes to its envelope. -/
def omegaIso : Sheaf.Ω (frameTopology T) ≅ (transcendentalSheaf T).toSheaf :=
  transcendentalIso.symm

@[simp]
theorem omegaIso_hom_app {p : Tᵒᵖ} (S : (Sheaf.Ω (frameTopology T)).obj.obj p) :
    ((omegaIso (T := T)).hom.hom.app p S).val = envelope S.val := rfl

/-- The morphism `1 ⟶ T` that picks, over each `p`, the maximal degree `p`
itself ("the maximum", `M`, locally). -/
def transcendentalTruth :
    Sheaf.terminal (frameTopology T) Types.isTerminalPUnit ⟶ (transcendentalSheaf T).toSheaf :=
  ObjectProperty.homMk
    { app := fun p => ↾fun _ => ⟨p.unop, le_rfl⟩
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun _ =>
        Subtype.ext (inf_eq_right.mpr (leOfHom f.unop)).symm }

/-- **Truth is the maximum.** Mathlib's `truth : 1 ⟶ Ω` (the maximal sieve)
becomes, under `omegaIso`, the map picking over each `p` the degree `p`. -/
theorem truth_comp_omegaIso :
    Sheaf.truth (frameTopology T) ≫ omegaIso.hom = transcendentalTruth := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext ?_)
  exact le_antisymm (envelope_le _) (le_envelope (f := 𝟙 p.unop) trivial)

/-- **The transcendental is a subobject classifier** of the sheaves on `T`:
Mathlib's classifier with `Ω` replaced by the transcendental sheaf and
`truth` by the maximum. -/
noncomputable def transcendentalClassifier :
    Subobject.Classifier (Sheaf (frameTopology T) (Type u)) :=
  (Sheaf.classifier (frameTopology T)).ofIso omegaIso (Iso.refl _)
    (fun F => (Sheaf.isTerminalTerminal (frameTopology T) Types.isTerminalPUnit).from F)
    transcendentalTruth
    (by rw [Iso.refl_inv, Category.id_comp]; exact truth_comp_omegaIso.symm)

theorem transcendentalClassifier_Ω :
    (transcendentalClassifier (T := T)).Ω = (transcendentalSheaf T).toSheaf := rfl

theorem transcendentalClassifier_truth :
    (transcendentalClassifier (T := T)).truth = transcendentalTruth := rfl

/-- **The characteristic map measures degrees of membership.** For a subsheaf
`m : F ↪ G` and a section `x` of `G` over `p`, the truth value `χ_m(x)` is a
degree below `p`, and `x` restricted to `r ≤ p` comes from `F` exactly when
`r ≤ χ_m(x)`. So `χ_m(x)` is the largest degree to which `x` belongs to `F`. -/
theorem le_χ_iff {F G : Sheaf (frameTopology T) (Type u)} (m : F ⟶ G) [Mono m] {p r : T}
    (h : r ≤ p) (x : G.obj.obj (op p)) :
    r ≤ ((transcendentalClassifier.χ m).hom.app (op p) x).val ↔
      ∃ a : F.obj.obj (op r), G.obj.map (homOfLE h).op x = m.hom.app (op r) a :=
  (mem_iff_of_isClosed ((Sheaf.χ m).hom.app (op p) x).property (homOfLE h)).symm

/-- A section `x` over `p` lies in the subsheaf exactly when its truth value
is the maximum `p` of its region. -/
theorem χ_eq_top_iff {F G : Sheaf (frameTopology T) (Type u)} (m : F ⟶ G) [Mono m] {p : T}
    (x : G.obj.obj (op p)) :
    ((transcendentalClassifier.χ m).hom.app (op p) x).val = p ↔
      ∃ a : F.obj.obj (op p), x = m.hom.app (op p) a := by
  have e : (homOfLE (le_refl p)).op = 𝟙 (op p) := rfl
  rw [le_antisymm_iff, and_iff_right ((transcendentalClassifier.χ m).hom.app (op p) x).property,
    le_χ_iff m le_rfl x, e, Functor.map_id_apply]

/-- **"And" is conjunction** (pp. 175–176). If `P` is the intersection of two
subsheaves `F₁, F₂ ⊆ G` (their pullback), the truth value of a section in `P`
is the conjunction of its truth values in `F₁` and in `F₂`. -/
theorem χ_inter {F₁ F₂ P G : Sheaf (frameTopology T) (Type u)} {m₁ : F₁ ⟶ G}
    {m₂ : F₂ ⟶ G} [Mono m₁] [Mono m₂] {f₁ : P ⟶ F₁} {f₂ : P ⟶ F₂}
    (h : IsPullback f₁ f₂ m₁ m₂) [Mono (f₁ ≫ m₁)] {p : T} (x : G.obj.obj (op p)) :
    ((transcendentalClassifier.χ (f₁ ≫ m₁)).hom.app (op p) x).val =
      ((transcendentalClassifier.χ m₁).hom.app (op p) x).val ⊓
        ((transcendentalClassifier.χ m₂).hom.app (op p) x).val := by
  have hw : ∀ r (a : P.obj.obj (op r)),
      m₁.hom.app (op r) (f₁.hom.app (op r) a) = m₂.hom.app (op r) (f₂.hom.app (op r) a) :=
    fun r a => congrArg (fun φ => φ.hom.app (op r) a) h.w
  apply le_antisymm
  · have hr := ((transcendentalClassifier.χ (f₁ ≫ m₁)).hom.app (op p) x).property
    obtain ⟨a, ha⟩ := (le_χ_iff (f₁ ≫ m₁) hr x).mp le_rfl
    refine le_inf ((le_χ_iff m₁ hr x).mpr ⟨f₁.hom.app _ a, ha⟩)
      ((le_χ_iff m₂ hr x).mpr ⟨f₂.hom.app _ a, ha.trans (hw _ a)⟩)
  · have hr : ((transcendentalClassifier.χ m₁).hom.app (op p) x).val ⊓
        ((transcendentalClassifier.χ m₂).hom.app (op p) x).val ≤ p :=
      inf_le_left.trans ((transcendentalClassifier.χ m₁).hom.app (op p) x).property
    obtain ⟨a₁, ha₁⟩ := (le_χ_iff m₁ hr x).mp inf_le_left
    obtain ⟨a₂, ha₂⟩ := (le_χ_iff m₂ hr x).mp inf_le_right
    obtain ⟨a, rfl, -⟩ := Types.exists_of_isPullback
      ((h.map (sheafToPresheaf _ _)).app (op _)) a₁ a₂ (ha₁.symm.trans ha₂)
    exact (le_χ_iff (f₁ ≫ m₁) hr x).mpr ⟨a, ha₁⟩

/-- **The global truth values of the topos are the degrees of `T`.** -/
def globalTruthValues :
    (Sheaf.terminal (frameTopology T) Types.isTerminalPUnit ⟶ (transcendentalSheaf T).toSheaf) ≃
      T where
  toFun η := (η.hom.app (op ⊤) PUnit.unit).val
  invFun q := ObjectProperty.homMk
    { app := fun p => ↾fun _ => ⟨q ⊓ p.unop, inf_le_right⟩
      naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (by
        change q ⊓ _ = q ⊓ _ ⊓ _
        rw [inf_assoc, inf_eq_right.mpr (leOfHom f.unop)]) }
  left_inv η := by
    apply Sheaf.hom_ext
    refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun u => Subtype.ext ?_)
    have h := NatTrans.naturality_apply η.hom (homOfLE (le_top : p.unop ≤ ⊤)).op PUnit.unit
    exact (congrArg Subtype.val h).symm
  right_inv q := inf_top_eq q

/-- **The subobjects of the terminal object are the degrees of `T`**: the
"truth values" of the world come from its transcendental alone (p. 173). -/
noncomputable def subobjectTerminalEquiv :
    Subobject (Sheaf.terminal (frameTopology T) Types.isTerminalPUnit) ≃ T :=
  ((transcendentalClassifier (T := T)).representableBy.homEquiv).symm.trans globalTruthValues

/-! ## Back in the world: the object of truth values in Badiou's terms -/

/-- **Identity of truth values is mutual dependence.** In the object built
from the transcendental sheaf, an element is a pair `(p, q)` with `q ≤ p`,
and two elements are identical to the degree `p ∩ p' ∩ (q ⇒ q') ∩ (q' ⇒ q)`:
on their common region, exactly as far as each depends on the other. -/
theorem transcendentalSheaf_Id (x y : (transcendentalSheaf T).Elt) :
    (transcendentalSheaf T).toAppearing.Id x y =
      x.fst ⊓ y.fst ⊓ ((x.snd.val ⇨ y.snd.val) ⊓ (y.snd.val ⇨ x.snd.val)) := by
  refine eq_of_forall_le_iff fun r => ?_
  change r ≤ (transcendentalSheaf T).IdF x y ↔ _
  rw [← (transcendentalSheaf T).agree_iff]
  constructor
  · rintro ⟨h₁, h₂, he⟩
    have he' : x.snd.val ⊓ r = y.snd.val ⊓ r := congrArg Subtype.val he
    refine le_inf (le_inf h₁ h₂) (le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_))
    · rw [inf_comm, he']; exact inf_le_left
    · rw [inf_comm, ← he']; exact inf_le_left
  · intro h
    have hx : r ⊓ x.snd.val ≤ y.snd.val :=
      le_himp_iff.mp (h.trans (inf_le_right.trans inf_le_left))
    have hy : r ⊓ y.snd.val ≤ x.snd.val :=
      le_himp_iff.mp (h.trans (inf_le_right.trans inf_le_right))
    refine ⟨h.trans (inf_le_left.trans inf_le_left), h.trans (inf_le_left.trans inf_le_right),
      Subtype.ext (le_antisymm ?_ ?_)⟩
    · change x.snd.val ⊓ r ≤ y.snd.val ⊓ r
      exact le_inf (by rw [inf_comm]; exact hx) inf_le_right
    · change y.snd.val ⊓ r ≤ x.snd.val ⊓ r
      exact le_inf (by rw [inf_comm]; exact hy) inf_le_right

/-- The existence of the truth value `(p, q)` is its region `p`. -/
theorem transcendentalSheaf_E (x : (transcendentalSheaf T).Elt) :
    (transcendentalSheaf T).toAppearing.E x = x.fst :=
  (transcendentalSheaf T).E_eq x

/-- The truth values that exist maximally are the degrees of `T` itself... -/
def maximalTruthValues :
    {x : (transcendentalSheaf T).Elt // (transcendentalSheaf T).toAppearing.E x = ⊤} ≃ T where
  toFun x := x.val.snd.val
  invFun q := ⟨⟨⊤, q, le_top⟩, transcendentalSheaf_E _⟩
  left_inv := by
    rintro ⟨⟨p, q⟩, hx⟩
    obtain rfl : p = ⊤ := (transcendentalSheaf_E _).symm.trans hx
    rfl
  right_inv _ := rfl

/-- ... and between two of them, identity is **mutual dependence**
`(q ⇒ q') ∩ (q' ⇒ q)`. -/
theorem Id_maximalTruthValues (q q' : T) :
    (transcendentalSheaf T).toAppearing.Id (maximalTruthValues.symm q).val
      (maximalTruthValues.symm q').val = (q ⇨ q') ⊓ (q' ⇨ q) := by
  rw [transcendentalSheaf_Id]
  change ⊤ ⊓ ⊤ ⊓ ((q ⇨ q') ⊓ (q' ⇨ q)) = _
  rw [inf_top_eq, top_inf_eq]

/-- Dependence is transitive: `(a ⇒ b) ∩ (b ⇒ c) ≤ a ⇒ c`. -/
theorem himp_inf_himp_le_himp (a b c : T) : (a ⇨ b) ⊓ (b ⇨ c) ≤ a ⇨ c := by
  rw [le_himp_iff, inf_comm (a ⇨ b)]
  exact himp_inf_himp_inf_le

/-- **The bare transcendental as an `Ω`-set**: the degrees of `T`, with
identity given by mutual dependence `(q ⇒ q') ∩ (q' ⇒ q)`. Every degree
exists maximally. -/
def dependenceAppearing : Appearing T T where
  Id q q' := (q ⇨ q') ⊓ (q' ⇨ q)
  symm _ _ := inf_comm _ _
  trans x y z := le_inf
    (calc (x ⇨ y) ⊓ (y ⇨ x) ⊓ ((y ⇨ z) ⊓ (z ⇨ y)) ≤ (x ⇨ y) ⊓ (y ⇨ z) :=
          inf_le_inf inf_le_left inf_le_left
      _ ≤ x ⇨ z := himp_inf_himp_le_himp x y z)
    (calc (x ⇨ y) ⊓ (y ⇨ x) ⊓ ((y ⇨ z) ⊓ (z ⇨ y)) ≤ (z ⇨ y) ⊓ (y ⇨ x) :=
          le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)
      _ ≤ z ⇨ x := himp_inf_himp_le_himp z y x)

theorem dependenceAppearing_E (q : T) : dependenceAppearing.E q = ⊤ := by
  change (q ⇨ q) ⊓ (q ⇨ q) = ⊤
  rw [himp_self, inf_top_eq]

/-- The maximally existing truth values of `truthValues` form a copy of the
bare transcendental `dependenceAppearing`: identity is preserved. -/
theorem Id_maximalTruthValues_eq (q q' : T) :
    (transcendentalSheaf T).toAppearing.Id (maximalTruthValues.symm q).val
      (maximalTruthValues.symm q').val = dependenceAppearing.Id q q' :=
  Id_maximalTruthValues q q'

/-- **The bare transcendental is not an object in Badiou's sense.** As soon
as `T` has two degrees, `(T, ⇔)` violates the postulate of materialism: the
null atom (constantly `µ`) is prescribed by no element, because nothing in
`(T, ⇔)` inexists. This is why the object of truth values of a world
(`World.truthValues`) must contain the localized degrees `(p, q)`, among
them an inexistent `(µ, µ)`. -/
theorem dependenceAppearing_not_materialist [Nontrivial T] :
    ¬ (dependenceAppearing (T := T)).Materialist := by
  intro h
  obtain ⟨a, ha⟩ :=
    h (fun _ => ⊥) ⟨fun _ _ => inf_le_left, fun _ _ => inf_le_left.trans bot_le⟩
  have h₁ : (⊥ : T) = dependenceAppearing.E a := congrFun ha a
  rw [dependenceAppearing_E] at h₁
  exact bot_ne_top h₁

namespace World

/-- **The object of truth values of a world**: the object of a world built
from the transcendental sheaf (`World.ofSheaf`). Its elements are the pairs
`(p, q)` with `q ≤ p`. -/
def truthValues : World T := ofSheaf (transcendentalSheaf T).toSheaf

theorem truthValues_app : (truthValues (T := T)).app = (transcendentalSheaf T).toAppearing :=
  rfl

/-- The classifier of the world transported from `transcendentalClassifier`. -/
noncomputable def classifier₀ : Subobject.Classifier (World T) :=
  transcendentalClassifier.ofEquivalence equivSheaf.symm

/-- Its object of truth values is isomorphic to `truthValues`. -/
noncomputable def classifier₀ΩIso : (classifier₀ (T := T)).Ω ≅ truthValues :=
  toSheaf.preimageIso (equivSheaf.counitIso.app _ ≪≫ (ofSheafIso _).symm)

/-- **The subobject classifier of the world**, with object of truth values
`truthValues`: the transcendental, as an object of the world. -/
noncomputable def truthClassifier : Subobject.Classifier (World T) :=
  classifier₀.ofIso classifier₀ΩIso (Iso.refl _) classifier₀.χ₀
    (classifier₀.truth ≫ classifier₀ΩIso.hom) (by rw [Iso.refl_inv, Category.id_comp])

theorem truthClassifier_Ω : (truthClassifier (T := T)).Ω = truthValues := rfl

end World

end LogicsOfWorlds
