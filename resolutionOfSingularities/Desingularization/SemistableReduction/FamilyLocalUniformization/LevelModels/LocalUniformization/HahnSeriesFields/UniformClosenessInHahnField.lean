import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.UniformClosenessNearCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusInvariantValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallLemmaAcrossValuations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

theorem uniformlyCloseInHahnField_of_hahnFieldIsLargeAndComplete (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField.UniformlyCloseInHahnField.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K₀ j T N n nA a FF ℓA X Y H hJ hE₁ hF₁
  obtain ⟨hB, hC⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  have : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : CompleteSpace (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := hC
  have hw := hB.ground
  have hDiv := hDv kk gr κ p hrk hH
  have hE0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) K₀ := by
    have h0 := H.elu K₀.val
    rwa [IntermediateField.fieldRange_val] at h0
  have hEK : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) :=
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.torusInvariantValuationIsGauss_of_isGround hw hDiv K₀ j T N a H.ess H.ai H.ga
      (fun i => (H.tor i).elim fun t ht => ⟨FF t, ht⟩)).2 hE0
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.nearPointUniformlyClose_of_preservesCenter hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.expNegEpsBoundedMonotoneTendsToOne_of_isGround hw hDiv) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.nearPointExtendsToField_of_isGround hw hDiv) hEK
    (hJ kk gr κ p hrk hH (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) H.vff hEK N a H.ga n FF nA ℓA)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialEquations.ballLemma_across_valuations kk gr κ p hrk hH (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) H.vff hEK N a H.ga n FF nA ℓA)
    Y H.preserves_center_lowers_corank hE₁ hF₁

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
