import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartTheoremOfInduction
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MonomialDivisors
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowCoeffsIntegralOfStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundsWithDualDerivation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormalizedRescaledExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusInvariantValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussExtensionOfFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtendedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IntegralFlowCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FramedShifts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValues
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FramedShiftOfCoordinateShift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FamilyGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlowRadius
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals

open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem chartTheorem_of_corankInduction {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω] (p : ℕ) [Fact p.Prime]
    [CharP kk p] (hO : IsAmbientFieldOfGround g Ω) (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial g.Eb Ω (normValuation Ω)) (hInd : CorankInduction g.Eb Ω) : ChartTheorem g.Eb Ω := by
  have hB : IsLargeExtension g.Eb Ω := isLargeExtension_of_isAmbientField g.ground Ω hO
  have : IsAlgClosed Ω := hO.algc
  have : CompleteSpace Ω := completeSpace_of_isCompleteV Ω hO.cpl
  exact chartTheoremFromInduction_of_charP g Ω p hO hB hInd (formalFlowRadiusProperties_of_existsChartExpNegEpsEqOne _ _ (existsChartExpNegEpsEqOne g.Eb Ω) hDiv) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.familiesExtendToGaussExtensions g.Eb Ω) (flowExtendsToGaussExtension g.Eb Ω) hDiv
    (torusInvariantValuationIsGauss_of_isGround hB.ground hDiv) (@existsFramedShiftOfCoordinateShift_of_isAlgClosed g.Eb Ω _ _ _ _ _)

end Desingularization.SemistableReduction.LevelIdeals
