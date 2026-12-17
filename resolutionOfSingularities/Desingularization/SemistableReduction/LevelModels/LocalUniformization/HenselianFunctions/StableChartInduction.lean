import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoordinateShiftStableChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValues
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartTheorem
universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

open Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences

theorem stableChartTheoremHahnOfInduction : Desingularization.SemistableReduction.LevelSubrings.StableChartTheoremHahnOfInduction.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ _ _ _ _ hO hB hInd hAF hFE hFlowExtendsToGaussExtension hDiv hTrivialExtension hLC K₀ j T hE hAI hExistsLocalUniformization hFull
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hO.algc
  intro N a hN hGa n FF hGrp hTor m Ax γ hγ A hA Ψ hΨ
  obtain ⟨s, u, c, ℓ, C, FF', Tor, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    CastChart.exists_stableChart_flowCoeffsIntegral_of_coordinateShifts p hB hInd hAF hFE hFlowExtendsToGaussExtension hDiv hTrivialExtension hLC K₀ j T hE hAI hExistsLocalUniformization hFull N a hN hGa n
      (fun t => toEquivFamily (FF t)) hGrp hTor m Ax γ hγ A hA Ψ hΨ
  exact ⟨s, u, c, ℓ, C, fun t => ofEquivFamily (FF' t), fun i => ofEquivFamily (Tor i), h1, h2, h3, h4, h5, h6, h7, h8⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
