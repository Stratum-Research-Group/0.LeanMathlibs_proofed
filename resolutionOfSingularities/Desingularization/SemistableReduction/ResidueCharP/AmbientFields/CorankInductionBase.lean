import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartTheoremOfCorankInduction
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CharacteristicSplitting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityOfGroundFields
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankZero

theorem corankInductionBase_of_flowProperties (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (hAx : FormalFlowRadiusProperties k Ω) (hSA : FlowCoeffsIntegralOfStable k Ω) (hUnitFlowCoeffOfMonomialWitness : HasUnitFlowCoeffOfMonomialWitness k Ω)
    (hExistsStableToricRefinement : ExistsStableToricRefinement k Ω (normValuation Ω)) (hStabilityProperties : StabilityProperties k Ω) (hTor : TorusInvariantValuationIsGauss k Ω)
    (hToric : ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], IsLargeExtension k Ω → ExistsToricRefinement k Ω (normValuation Ω)) : CorankInductionBase k Ω := by
  intro p _ _ _ _ _ hBig K₀ j T hfin hind hall _ hfull hcor N a _ hgauss n St M _ _ g hg A hA Ψ hΨ
  have hK₀ : HasMonomialLocalUniformization (normValuation Ω) K₀ := by
    have := hall K₀.val
    rwa [IntermediateField.fieldRange_val] at this
  have hMonomialLocalUniformization : HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K₀ T) :=
    (hTor K₀ j T N a hfin hind hgauss fun i => (St.tori i).elim fun t ht => ⟨St.family t, ht⟩).2 hK₀
  have hth : ∀ l, 0 < (St.Ax l).radius := fun l => (hAx hBig _ (St.Ax l)).2.1 hfull hMonomialLocalUniformization
  have hE : adjoinParams (adjoinParams K₀ T) (![] : Fin 0 → Ω) = adjoinParams K₀ T := by
    simp only [adjoinParams, Set.range_eq_empty, IntermediateField.adjoin_empty, sup_bot_eq]
  obtain ⟨C, FF', hD, hS, hB', hF, hR⟩ := exists_valuationChart_and_stable_families_of_eq_adjoinParams hBig hAx hSA hUnitFlowCoeffOfMonomialWitness hExistsStableToricRefinement hStabilityProperties (hToric hBig) St hgauss hMonomialLocalUniformization hcor A hA Ψ hΨ
    (adjoinParams (adjoinParams K₀ T) (![] : Fin 0 → Ω)) le_sup_left hE (Set.range (![] : Fin 0 → Ω))
  refine ⟨0, ![], ![], fun l => Fin.castAdd 0 (St.var l), C, FF', fun i => i.elim0, isGaussTuple_fin_zero _ _ _,
    ?_, hS, fun i => i.elim0, fun l B hB hSg => ?_, fun t => ⟨(hF t).1, fun i => i.elim0, (hF t).2⟩,
    fun _ i => i.elim0, fun l => ?_⟩
  · simpa only [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq] using hD
  · simpa only [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq] using hB' l B hB hSg
  · rw [Fin.append_left, St.var_norm l]
    exact ⟨min_le_left _ _, lt_mul_of_one_lt_right (hth l) hg, fun _ => rfl,
      Or.inl ⟨_, St.var_mem l, rfl⟩, fun A' hA' => by rw [← St.var_norm l]; exact hR l A' hA'⟩

theorem corankInductionBase_of_isAmbientFieldOfGround {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω]
    (hO : IsAmbientFieldOfGround g Ω) (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial g.Eb Ω (normValuation Ω)) : CorankInductionBase g.Eb Ω := by
  have hB : IsLargeExtension g.Eb Ω := isLargeExtension_of_isAmbientField g.ground Ω hO
  have : IsAlgClosed Ω := hO.algc
  have : CompleteSpace Ω := completeSpace_of_isCompleteV Ω hO.cpl
  exact corankInductionBase_of_flowProperties g.Eb Ω (formalFlowRadiusProperties_of_existsChartExpNegEpsEqOne _ _ (existsChartExpNegEpsEqOne g.Eb Ω) hDiv) (flowCoeffsIntegralOfStable g.Eb Ω) hasUnitFlowCoeffOfMonomialWitness (ChartHenselizationProperties.existsStableToricRefinement hB.ground)
    (stabilityProperties_of_isGround hB.ground) (torusInvariantValuationIsGauss_of_isGround hB.ground hDiv) (fun hB' => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.existsToricRefinement hB'.ground)

end Desingularization.SemistableReduction.LevelIdeals
