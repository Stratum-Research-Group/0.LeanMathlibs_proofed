import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedTrivialMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SupportBoundReductions
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer
universe u v w x

theorem stabilizedHasFlatSupportRankLeTrdeg : StabilizedHasFlatSupportRankLeTrdeg.{u, v, w, x} := by
  intro k₀ k K κ₀ κ _ _ _ _ _ _ _ _ _ _ _ _ _ hT n hn P hP y hy
  classical
  have := hT
  obtain ⟨s, hs, halg⟩ := exists_finset_card_le_trdeg_isAlgebraic k K hn
  have key : ∀ s : Finset K, ∃ (Q : K →ₐ[k] RealHahnSeriesField κ) (S : Set κ), y = toNearQuotient Q ∧
      (algebraicMatroid κ₀ κ).eRk S ≤ s.card ∧ ∀ t ∈ s, ∀ γ, (Q t).coeff γ ∈ (algebraicMatroid κ₀ κ).closure S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨Q, hQ⟩ := toNearQuotient_surjective y
      exact ⟨Q, ∅, hQ, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨Q, S, hQ, hS, ht⟩ := ih
      rw [Finset.card_insert_of_notMem ha]
      by_cases h : ∀ γ, (Q a).coeff γ ∈ (algebraicMatroid κ₀ κ).closure S
      · refine ⟨Q, S, hQ, hS.trans (by exact_mod_cast Nat.le_succ _), fun t h' => ?_⟩
        rcases Finset.mem_insert.1 h' with rfl | h'
        exacts [h, ht t h']
      obtain ⟨γ, h1, h2⟩ := CoeffsInBaseField.exists_gradedTrivial_move_fixing_closure (k := k) h
      let b' : RealHahnSeriesField κ := RealHahnSeriesField.mk (fun δ => if δ ≤ γ then (Q a).coeff δ else 0)
        ((Q a).isWF_support.mono fun δ hδ e => hδ (by simp [e]))
      obtain ⟨ρ, hρ, h3, h4⟩ := h2 b' fun δ hδ => if_pos hδ
      have hsub : (algebraicMatroid κ₀ κ).closure S ⊆ (algebraicMatroid κ₀ κ).closure (insert ((Q a).coeff γ) S) :=
        (algebraicMatroid κ₀ κ).closure_subset_closure (subset_insert _ _)
      refine ⟨(ρ : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q, insert ((Q a).coeff γ) S, ?_, ?_, fun t h' δ => ?_⟩
      · have := hy ⟨ρ, gradedTrivial_le_isometries hρ⟩ hρ fun f => h4 _ fun δ => by
          obtain ⟨c, hc⟩ := hP f δ
          rw [← hc]
          exact algebraMap_mem_closure S c
        rw [← this, hQ]
        rfl
      · refine ((algebraicMatroid κ₀ κ).eRk_insert_le_add_one _ _).trans ?_
        push_cast
        gcongr
      · change (ρ (Q t)).coeff δ ∈ _
        rcases Finset.mem_insert.1 h' with rfl | h'
        · rw [h3]
          change (if δ ≤ γ then (Q t).coeff δ else 0) ∈ _
          split_ifs with hδ
          · rcases hδ.lt_or_eq with hδ | rfl
            · exact hsub (h1 δ hδ)
            · exact (algebraicMatroid κ₀ κ).subset_closure _ (subset_univ _) (mem_insert _ _)
          · simpa using algebraMap_mem_closure (insert ((Q t).coeff γ) S) (0 : κ₀)
        · rw [h4 _ (ht t h')]
          exact hsub (ht t h' δ)
  obtain ⟨Q, S, hQ, hS, ht⟩ := key s
  refine ⟨(algebraicMatroid κ₀ κ).closure S, (algebraicMatroid κ₀ κ).isFlat_closure S, ?_, fun σ hσ => ?_⟩
  · rw [Matroid.eRk_closure_eq]
    exact hS.trans (by exact_mod_cast hs)
  · rw [hQ, smul_toNearQuotient]
    exact congrArg toNearQuotient (AlgHom.ext fun f => hT.coeffAction_apply_eq_self_of_coeff_invariant σ fun γ =>
      hσ _ (CoeffsInBaseField.coeff_mem_closure_of_isAlgebraic (halg f) Q ht γ))

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
