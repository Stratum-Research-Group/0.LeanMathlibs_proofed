import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.PointExtensionToHenselization
import Desingularization.SemistableReduction.StableCharts.StableToricRefinement
import Desingularization.SemistableReduction.StableCharts.StableToricRefinementBallBound
import Desingularization.SemistableReduction.StableCharts.ChartDescent
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement Desingularization.SemistableReduction.FormalFlows.HenselizationToricCover
namespace NormValuationDescent
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CompleteSpace Ω]
  [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]

theorem existsToricRefinementMonomial_normValuation (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : ExistsToricRefinementMonomial k Ω (normValuation Ω) :=
  existsToricRefinementMonomial_of_existsToricRefinement hw (Charts.TrivialOnBase.existsToricRefinement_of_isTrivialOnBase hw) (Charts.TrivialOnBase.existsUniquePointOfCoordinates_of_isTrivialOnBase hw) (Charts.TrivialOnBase.chartIsRegularLocalRing_of_isTrivialOnBase hw)

theorem primitiveHenselRootExists_normValuation (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : PrimitiveHenselRootExists k Ω (normValuation Ω) :=
  primitiveHenselRootExists_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw)

theorem chartHenselizationClosed_normValuation (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : ChartHenselizationClosed k Ω (normValuation Ω) :=
  chartHenselizationClosed_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw)

theorem existsChartDescent_normValuation (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : ExistsChartDescent k Ω (normValuation Ω) :=
  existsChartDescent_of_abhyankarInequality hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw) (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw) (Charts.TrivialOnBase.coordinateIdealsPrime_of_isTrivialOnBase hw)

theorem henselizationAdjoinCoveredByToricRefinements_normValuation (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : HenselizationAdjoinCoveredByToricRefinements k Ω (normValuation Ω) :=
  henselizationAdjoinCoveredByToricRefinements_of_existsToricRefinement (Charts.TrivialOnBase.existsToricRefinement_of_isTrivialOnBase hw) (Charts.TrivialOnBase.chartExtendsSameResidueField_of_isTrivialOnBase hw) (Charts.TrivialOnBase.coordinateIdealsPrime_of_isTrivialOnBase hw) (Charts.TrivialOnBase.chartExtendsTranscendentalResidue_of_isTrivialOnBase hw)
    (Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw) (Charts.TrivialOnBase.residueTranscendentalOrHasMinpoly_of_isTrivialOnBase hw) (Charts.TrivialOnBase.existsChartOfAdjoinHenselRoot_of_isTrivialOnBase hw) (ImmediateExtensions.HenselizationPropositions.existsHenselianRootGenerator hw)

theorem existsStableToricRefinement_normValuation (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : ExistsStableToricRefinement k Ω (normValuation Ω) :=
  existsStableToricRefinement_of_henselizationIsImmediateIdempotent (Charts.TrivialOnBase.existsToricRefinement_of_isTrivialOnBase hw) (chartHenselizationClosed_normValuation hw) (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw) (Charts.TrivialOnBase.chartExtendsTranscendentalResidue_of_isTrivialOnBase hw)
    (Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw) (Charts.TrivialOnBase.residueTranscendentalOrHasMinpoly_of_isTrivialOnBase hw) (henselizationAdjoinCoveredByToricRefinements_normValuation hw)

theorem pointExtendsToHenselization_normValuation (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (hPointsExtend : PointsExtendToHenselization k Ω) :
    PointExtendsToHenselization k Ω (normValuation Ω) :=
  pointExtendsToHenselization_of_pointsExtendToHenselization (chartHenselizationClosed_normValuation hw) hPointsExtend

theorem existsStableToricRefinementOfBallBound_normValuation (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (hPointsExtend : PointsExtendToHenselization k Ω) : ExistsStableToricRefinementOfBallBound k Ω (normValuation Ω) :=
  existsStableToricRefinementOfBallBound (existsToricRefinementMonomial_normValuation hw) (primitiveHenselRootExists_normValuation hw) (chartHenselizationClosed_normValuation hw) (Charts.TrivialOnBase.existsChartOfAdjoinHenselRoot_of_isTrivialOnBase hw) (Charts.TrivialOnBase.chartExtendsSameResidueField_of_isTrivialOnBase hw)
    (Charts.TrivialOnBase.coordinateIdealsPrime_of_isTrivialOnBase hw) (Charts.TrivialOnBase.chartExtendsTranscendentalResidue_of_isTrivialOnBase hw) (Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw) (Charts.TrivialOnBase.residueTranscendentalOrHasMinpoly_of_isTrivialOnBase hw)
    (pointExtendsToHenselization_normValuation hw hPointsExtend)

end NormValuationDescent
end Desingularization.SemistableReduction.FormalFlows
