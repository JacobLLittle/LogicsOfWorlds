/-
Being and Event, Meditation 34 §6: "the generic extension does not contain any
ordinal which is not already in the fundamental situation" (pp. 384–386;
repeated on pp. 428 and 475).

Over the vendored forcing library `ZFCForcing` (see `ZFCForcing/README.md`), for
an arbitrary model `M ⊨ ZFC` (countable or not, transitive or not) and any
generic filter `G`:

* `ordinal_subset_nameRank`: if a condition forces a name `σ` to equal the check
  name `β̌` of an ordinal `β`, then `β` is contained in the nominal rank of `σ`.
  This is the step Badiou's proof needs and does not give (see below).
* `ordinals_exactly`: an element of `M[G]` is an ordinal of `M[G]` iff it is the
  image of an ordinal of `M`.

Badiou's proof (p. 385): suppose some ordinal belongs to `S(♀)` and not to `S`,
take the least one, `α`. "Because α belongs to S(♀), it has a name in S. But in
fact, we know of such a name": the name `μ = {⟨μ(β), ∅⟩ / β ∈ α}` built from the
canonical names of the elements of `α`. Its nominal rank is at least `α`, so
`μ ∉ S`, "and thus the ordinal α is not named in S". The last step is a gap. The
hypothesis gives *some* name `ν ∈ S` with `R♀(ν) = α`, and nothing says `ν` is the
canonical `μ`. What is needed is that *every* name whose referent is `α` has
nominal rank at least `α`, which is `ordinal_subset_nameRank` (a name `ν` with
`R♀(ν) = α` has a condition of `♀` forcing `ν = α̌`). With it, the minimality of
`α` is not even needed.
-/
import ZFCForcing.Forcing.Cardinals

namespace BeingAndEvent
namespace Subject

open FirstOrder FirstOrder.Language
open ZFCForcing ZFCForcing.L_ZFC ZFCForcing.Model ZFCForcing.Forcing

section Ordinals

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] (ℙ : ForcingPoset M)

/-- "`τ` lies in the stage `α` of the name hierarchy" is a definable relation. -/
lemma def2_memNameStage : Def2 M (fun τ α => τ ∈ₘ pNameStage ℙ α) :=
  (Def2.ex_of_def3 ((Def3.of_def2_12 (defFn1_pNameStage ℙ)).and
    (Def3.of_def2_02 Def2.mem))).iff_of_equiv
    fun _τ α => ⟨fun ⟨_S, hS, hm⟩ => hS ▸ hm, fun h => ⟨pNameStage ℙ α, rfl, h⟩⟩

/-- The nominal rank is a definable function inside `M` (it is `ordMinM` of a
definable relation; proofs of definability are irrelevant). -/
lemma defFn1_nameRank : DefFn1 M (nameRank ℙ) := defFn1_ordMinM (def2_memNameStage ℙ)

/-- **The nominal rank bounds the ordinal that a name designates.** If a
condition `p` forces the name `σ` to equal `β̌`, the canonical name of an ordinal
`β` of `M`, then `β ⊆ nameRank σ`.

By induction on `β`, inside `M`. For `γ ∈ β`, the pair `⟨γ̌, ∅⟩` lies in `β̌`, so
forcing `σ = β̌` supplies a pair `⟨σ', s⟩ ∈ σ` and a condition forcing `σ' = γ̌`;
by induction `γ ⊆ nameRank σ'`, and `nameRank σ' ∈ nameRank σ`. -/
theorem ordinal_subset_nameRank :
    ∀ β : M, IsOrdinalM β → ∀ σ p : M, ForcesEq ℙ p σ (checkM ℙ β) → IsPName ℙ σ →
      β ⊆ₘ nameRank ℙ σ := by
  have hP : Def1 M (fun β => ∀ σ p : M, ForcesEq ℙ p σ (checkM ℙ β) → IsPName ℙ σ →
      β ⊆ₘ nameRank ℙ σ) := by
    have hfe : Def3 M (fun β σ p => ForcesEq ℙ p σ (checkM ℙ β)) := by
      have h4 : Definable M (fun xs : Fin 4 → M =>
          checkM ℙ (xs 0) = xs 3 ∧ ForcesEq ℙ (xs 2) (xs 1) (xs 3)) :=
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![0, 3] : Fin 2 → Fin 4)) (defFn1_checkM ℙ))).and
        (Definable.iff_of_equiv (fun xs => by simp)
          (Definable.reindex (g := (![2, 1, 3] : Fin 3 → Fin 4)) (def3_forcesEq ℙ)))
      exact (Definable.ex h4).iff_of_equiv fun xs => by
        simp only [Fin.snoc]
        exact ⟨fun ⟨c, hc, h⟩ => hc ▸ h, fun h => ⟨_, rfl, h⟩⟩
    have hsub : Def2 M (fun β σ => β ⊆ₘ nameRank ℙ σ) :=
      (Def2.ex_of_def3 ((Def3.of_def2_12 (defFn1_nameRank ℙ)).and
        (Def3.of_def2_02 def2_subM))).iff_of_equiv
        fun β σ => ⟨fun ⟨r, hr, h⟩ => hr ▸ h, fun h => ⟨nameRank ℙ σ, rfl, h⟩⟩
    exact Def1.all_of_def2 (Def2.all_of_def3
      (hfe.imp ((Def3.of_def1_1 (def1_isPName ℙ)).imp (Def3.of_def2_01 hsub))))
  refine ord_ind hP (fun β hβ ih σ p hfe hσ => ?_)
  obtain ⟨hp, -, -⟩ := forcesEq_mem_P ℙ hfe
  have hunf := ((forcesEq_iff ℙ hp hσ (isPName_checkM ℙ β)).mp hfe).2
  intro γ hγ
  have hγord : IsOrdinalM γ := isOrdinalM_mem hβ hγ
  obtain ⟨r, σ', s, hrp, hσ's, -, hfe'⟩ := hunf (checkM ℙ γ) ℙ.one
    ((mem_checkM ℙ).mpr ⟨γ, hγ, rfl⟩) p (ple_refl ℙ hp) (ple_one ℙ hp)
  have hσ' : IsPName ℙ σ' := (isPName_of_mem ℙ hσ hσ's).1
  have hsub : γ ⊆ₘ nameRank ℙ σ' := ih γ hγ σ' r (forcesEq_symm ℙ hfe') hσ'
  have hlt : nameRank ℙ σ' ∈ₘ nameRank ℙ σ := nameRank_lt_of_mem ℙ hσ hσ's
  rcases (ord_sub_iff hγord (nameRank_spec ℙ hσ').1).mp hsub with h | h
  · exact ord_mem_trans (nameRank_spec ℙ hσ).1 h hlt
  · rw [h]; exact hlt

variable {ℙ}

/-- **The ordinals of the generic extension are exactly those of the situation**
(Meditation 34 §6, pp. 384–386; also pp. 428 and 475). Every ordinal of `S(♀)` is
the image, under the canonical embedding, of an ordinal of `S`. -/
theorem exists_ordinal_embed {G : Set M} (hG : IsGenericFilter ℙ G) (x : ForcingExt ℙ hG)
    (hx : IsOrdinalM x) : ∃ β : M, IsOrdinalM β ∧ x = embedG ℙ hG β := by
  obtain ⟨τ, rfl⟩ : ∃ τ : PName ℙ, mkExt ℙ hG τ = x := Quot.exists_rep x
  have hθ := nameRank_spec ℙ τ.property
  have hβ₀ : IsOrdinalM (succOrdM (nameRank ℙ τ.val)) := isOrdinalM_succ hθ.1
  have hθβ₀ : nameRank ℙ τ.val ∈ₘ succOrdM (nameRank ℙ τ.val) := mem_succOrdM.mpr (Or.inl rfl)
  have hxβ₀ : mkExt ℙ hG τ ∈ₘ embedG ℙ hG (succOrdM (nameRank ℙ τ.val)) := by
    rcases ord_trichotomy hx ((embedG_isOrdinalM ℙ hG).mpr hβ₀) with h | h | h
    · exact h
    · -- `x = β̌₀`: then `β₀ ⊆ nameRank τ`, so `θ ∈ θ`.
      exfalso
      obtain ⟨p, -, hp⟩ := (mkExt_eq_iff ℙ hG τ ⟨_, isPName_checkM ℙ _⟩).mp h
      have h1 := ordinal_subset_nameRank ℙ _ hβ₀ τ.val p hp τ.property _ hθβ₀
      exact hθ.1.2.1 _ h1 h1
    · -- `β̌₀ ∈ x`: then `β̌₀` is named by some `π` of lower rank than `τ`.
      exfalso
      obtain ⟨π, s, hmem, -, heq⟩ := (memG_iff ℙ hG _ τ).mp h
      obtain ⟨q, -, hq⟩ := (mkExt_eq_iff ℙ hG ⟨_, isPName_checkM ℙ _⟩ _).mp heq
      have h1 := ordinal_subset_nameRank ℙ _ hβ₀ π q (forcesEq_symm ℙ hq)
        (isPName_of_mem ℙ τ.property hmem).1 _ hθβ₀
      have h2 := ord_mem_trans hθ.1 h1 (nameRank_lt_of_mem ℙ τ.property hmem)
      exact hθ.1.2.1 _ h2 h2
  obtain ⟨y, hy, hxy⟩ := (mem_embedG_iff ℙ hG _ _).mp hxβ₀
  exact ⟨y, isOrdinalM_mem hβ₀ hy, hxy⟩

/-- `ordinals_exactly`: `x` is an ordinal of `S(♀)` iff it is `β̌` for an ordinal
`β` of `S`. -/
theorem ordinals_exactly {G : Set M} (hG : IsGenericFilter ℙ G) (x : ForcingExt ℙ hG) :
    IsOrdinalM x ↔ ∃ β : M, IsOrdinalM β ∧ x = embedG ℙ hG β :=
  ⟨exists_ordinal_embed hG x, fun ⟨_, hβ, hx⟩ => hx ▸ (embedG_isOrdinalM ℙ hG).mpr hβ⟩

end Ordinals

end Subject
end BeingAndEvent
