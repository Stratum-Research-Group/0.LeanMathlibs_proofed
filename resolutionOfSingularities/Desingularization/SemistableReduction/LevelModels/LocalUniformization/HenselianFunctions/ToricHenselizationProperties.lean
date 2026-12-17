import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointExtensionToHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementOfImmediateHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementOfChartExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialOfConstantNormOnBall
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationUnionToric
namespace ChartHenselizationProperties
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CompleteSpace Ω]
  [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem monomialOfConstantNormOnBall (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : MonomialOfConstantNormOnBall k Ω (normValuation Ω) :=
  monomialOfConstantNormOnBall_of_isGround hw

theorem henselizationHasPrimitiveHenselRoot (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : HenselizationHasPrimitiveHenselRoot k Ω (normValuation Ω) :=
  henselizationHasPrimitiveHenselRoot_of_chartRingsNormal (ValuationCharts.GroundFields.chartRingsNormal hw)

theorem chartHenselizationIsLocalIdempotent (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω) :=
  chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (ValuationCharts.GroundFields.chartRingsNormal hw)

theorem chartDescendsAlongEmbedding (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : ChartDescendsAlongEmbedding k Ω (normValuation Ω) :=
  chartDescendsAlongEmbedding_of_chartRingsNormal hw (ValuationCharts.GroundFields.chartRingsNormal hw)

theorem henselizationUnionToric (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : HenselizationUnionToric k Ω (normValuation Ω) :=
  henselizationUnionToric_of_isAlgClosed (ValuationCharts.GroundFields.chartHasStandardPresentation hw) (ValuationCharts.GroundFields.existsToricRefinement hw) ValuationCharts.GroundFields.chartExtendsSameResidue ValuationCharts.GroundFields.chartExtendsTranscendentalResidue
    (ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround hw) ValuationCharts.GroundFields.residueTranscendentalOrMinpoly (ValuationCharts.GroundFields.chartExtendsAlongHenselRoot hw)
    (HenselianValuations.HenselizationAndKrasner.henselizationGeneratedByHenselRoot (ValuationCharts.GroundFields.isAdmissibleBase hw))

theorem existsStableToricRefinement (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : ExistsStableToricRefinement k Ω (normValuation Ω) :=
  existsStableToricRefinement_of_henselizationIsImmediateField (ValuationCharts.GroundFields.existsToricRefinement hw) (chartHenselizationIsLocalIdempotent hw) (HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField (ValuationCharts.GroundFields.isAdmissibleBase hw))
    ValuationCharts.GroundFields.chartExtendsTranscendentalResidue (ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround hw) ValuationCharts.GroundFields.residueTranscendentalOrMinpoly (henselizationUnionToric hw)

theorem pointExtendsToHenselization (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) (hPointsExtend : ChartPointsExtendToHenselization k Ω) :
    PointExtendsToHenselization k Ω (normValuation Ω) :=
  pointExtendsToHenselization_of_chartPointsExtend (chartHenselizationIsLocalIdempotent hw) hPointsExtend

theorem existsToricRefinementEventuallyStable (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) (hPointsExtend : ChartPointsExtendToHenselization k Ω) :
    ExistsToricRefinementEventuallyStable k Ω (normValuation Ω) :=
  existsToricRefinementEventuallyStable_of_chartExtensions (monomialOfConstantNormOnBall hw) (henselizationHasPrimitiveHenselRoot hw) (chartHenselizationIsLocalIdempotent hw) (ValuationCharts.GroundFields.chartExtendsAlongHenselRoot hw)
    ValuationCharts.GroundFields.chartExtendsSameResidue ValuationCharts.GroundFields.chartExtendsTranscendentalResidue (ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround hw) ValuationCharts.GroundFields.residueTranscendentalOrMinpoly
    (pointExtendsToHenselization hw hPointsExtend)

end ChartHenselizationProperties
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
