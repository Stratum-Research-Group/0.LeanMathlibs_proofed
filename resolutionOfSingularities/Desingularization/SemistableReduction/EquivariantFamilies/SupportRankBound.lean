import Desingularization.HahnEmbedding.CoefficientsOutsideClosure

open Set

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.FixingPairSubgroups
universe u v w x

theorem exists_support_rank_le_trdeg : Desingularization.AbsorbingWords.ExistsSupportRankLeTrdeg.{u, v, w, x} := by
  intro k K κ₀ κ _ _ _ _ _ _ _ _ _ _ n hn P hP y hy
  classical
  obtain ⟨s, hs, halg⟩ := Desingularization.AbsorbingWords.FixingPairSubgroups.exists_finset_card_le_isAlgebraic_of_trdeg_le k K hn
  have key : ∀ s : Finset K, ∃ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (S : Set κ), y = Desingularization.AbsorbingWords.embeddingClass Q ∧
      (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).eRk S ≤ s.card ∧ ∀ t ∈ s, ∀ γ, (Q t).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨Q, hQ⟩ := Desingularization.AbsorbingWords.embeddingClass_surjective y
      exact ⟨Q, ∅, hQ, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨Q, S, hQ, hS, ht⟩ := ih
      rw [Finset.card_insert_of_notMem ha]
      by_cases h : ∀ γ, (Q a).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure S
      · refine ⟨Q, S, hQ, hS.trans (by exact_mod_cast Nat.le_succ _), fun t h' => ?_⟩
        rcases Finset.mem_insert.1 h' with rfl | h'
        exacts [h, ht t h']
      obtain ⟨γ, h1, h2⟩ := Desingularization.AbsorbingWords.FixingPairSubgroups.exists_grTrivialAut_map_eq_of_coeff_not_mem_closure k h
      let b' : Desingularization.AbsorbingWords.RealHahnSeries κ := Desingularization.AbsorbingWords.RealHahnSeries.mk (fun δ => if δ ≤ γ then (Q a).coeff δ else 0)
        ((Q a).isWF_support_coeff.mono fun δ hδ e => hδ (by simp [e]))
      obtain ⟨ρ, hρ, h3, h4⟩ := h2 b' fun δ hδ => if_pos hδ
      have hsub : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure S ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure (insert ((Q a).coeff γ) S) :=
        (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure_subset_closure (subset_insert _ _)
      refine ⟨(ρ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q, insert ((Q a).coeff γ) S, ?_, ?_, fun t h' δ => ?_⟩
      · have := hy ⟨ρ, Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hρ⟩ hρ fun f => h4 _ fun δ => by
          obtain ⟨c, hc⟩ := hP f δ
          rw [← hc]
          exact Desingularization.AbsorbingWords.FixingPairSubgroups.algebraMap_mem_algebraicMatroid_closure S c
        rw [← this, hQ]
        rfl
      · refine ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).eRk_insert_le_add_one _ _).trans ?_
        push_cast
        gcongr
      · change (ρ (Q t)).coeff δ ∈ _
        rcases Finset.mem_insert.1 h' with rfl | h'
        · rw [h3]
          change (if δ ≤ γ then (Q t).coeff δ else 0) ∈ _
          split_ifs with hδ
          · rcases hδ.lt_or_eq with hδ | rfl
            · exact hsub (h1 δ hδ)
            · exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).subset_closure _ (subset_univ _) (mem_insert _ _)
          · simpa using Desingularization.AbsorbingWords.FixingPairSubgroups.algebraMap_mem_algebraicMatroid_closure (insert ((Q t).coeff γ) S) (0 : κ₀)
        · rw [h4 _ (ht t h')]
          exact hsub (ht t h' δ)
  obtain ⟨Q, S, hQ, hS, ht⟩ := key s
  refine ⟨(Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).closure S, (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).isFlat_closure S, ?_, fun σ hσ => ?_⟩
  · rw [Matroid.eRk_closure_eq]
    exact hS.trans (by exact_mod_cast hs)
  · rw [hQ, Desingularization.AbsorbingWords.smul_embeddingClass]
    exact congrArg Desingularization.AbsorbingWords.embeddingClass (AlgHom.ext fun f => Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_apply_eq_self k σ fun γ =>
      hσ _ (Desingularization.AbsorbingWords.FixingPairSubgroups.coeff_mem_closure_of_isAlgebraic (halg f) Q ht γ))

end Desingularization.SemistableReduction.EquivariantActions
