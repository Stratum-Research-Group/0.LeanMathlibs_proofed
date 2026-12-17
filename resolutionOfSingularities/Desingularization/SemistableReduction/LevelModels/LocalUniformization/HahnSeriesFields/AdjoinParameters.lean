import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LaurentMonomialNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSplitByMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldLocalUniformization
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MonomialRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem essFiniteType_sup_adjoin {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K)
    (S : Set Ω) (hS : S.Finite) :
    Algebra.EssFiniteType k (K ⊔ adjoin k S : IntermediateField k Ω) :=
  essFiniteType_iff.2 (fg_sup (essFiniteType_iff.1 hK) (fg_adjoin_of_finite hS))

theorem adjoinParams_succ (K : IntermediateField k (Ω)) {n : ℕ} (T : Fin (n + 1) → Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K (Fin.tail T) ⊔ k⟮T 0⟯ := by
  have hr : Set.range T = {T 0} ∪ Set.range (Fin.tail T) := by
    conv_lhs => rw [← Fin.cons_self_tail T]
    rw [Fin.range_cons, Set.insert_eq]
  show K ⊔ adjoin k (Set.range T) = K ⊔ adjoin k (Set.range (Fin.tail T)) ⊔ adjoin k {T 0}
  rw [hr, adjoin_union, sup_comm (adjoin k {T 0}), ← sup_assoc]

theorem adjoinParams_zero (K : IntermediateField k (Ω)) (T : Fin 0 → Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K T = K := by
  show K ⊔ adjoin k (Set.range T) = K
  rw [Set.range_eq_empty, adjoin_empty, sup_bot_eq]

theorem adjoinParams_trdeg_and_rank_of_isGaussTuple [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed (Ω)]
    (hgd : delta% Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (K₀ : IntermediateField k (Ω)) (hK₀ : Algebra.EssFiniteType k K₀) :
    ∀ (n : ℕ) (T : Fin n → Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω)) K₀.val T (fun i => ‖T i‖₊) → (∀ i, T i ≠ 0) →
      Algebra.trdeg k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) = Algebra.trdeg k K₀ + n ∧
      Desingularization.SemistableReduction.TerminalPresentations.rationalRank k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) + Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) =
        Desingularization.SemistableReduction.TerminalPresentations.rationalRank k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω)) K₀) + Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω)) K₀) + n := by
  have hgd' : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := hgd
  intro n
  induction n with
  | zero =>
    intro T _ _
    rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MonomialRefinement.adjoinParams_zero]
    simp
  | succ n ih =>
    intro T hG hT0
    obtain ⟨ih1, ih2⟩ := ih (Fin.tail T) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialChartOfGaussTuple.isGaussTuple_tail hG) (fun i => hT0 i.succ)
    have hE : Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.tail T)) :=
      Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MonomialRefinement.essFiniteType_sup_adjoin hK₀ (Set.range (Fin.tail T)) (Set.finite_range _)
    have hr0 : (fun i => ‖T i‖₊) 0 ≠ 0 := by simpa using hT0 0
    have hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsGaussVariable (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.tail T)) (T 0) :=
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialChartOfGaussTuple.isGaussVariable_head_of_ne_zero hG hr0
    obtain ⟨htr, hA, hB⟩ :=
      Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround (w := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) hgd' (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.tail T)) (T 0) hE hg
    rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MonomialRefinement.adjoinParams_succ]
    refine ⟨?_, ?_⟩
    · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.trdeg_sup_adjoin_of_transcendental htr, ih1, Nat.cast_succ, add_assoc]
    · by_cases hc : ∃ m : ℕ, 0 < m ∧ ∃ h ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.tail T), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω) (T 0) ^ m = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Ω) h
      · obtain ⟨h1, h2⟩ := hB hc
        rw [h1, h2]; omega
      · obtain ⟨h1, h2⟩ := hA (fun m hm h hh he => hc ⟨m, hm, h, hh, he⟩)
        rw [h1, h2]; omega

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MonomialRefinement
