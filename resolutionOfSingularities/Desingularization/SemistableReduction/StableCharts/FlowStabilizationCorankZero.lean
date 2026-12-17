import Desingularization.SemistableReduction.StableCharts.CorankZeroFlowStabilization
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
universe u
namespace Desingularization.SemistableReduction.FormalFlows
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem flowStabilizationCorankZero (hAx : FormalFlowRadiusProperties k Ω) (hSA : ScaledCoeffsInChartOfStable k Ω) (hUnitScaledCoeff : HasUnitScaledCoeffOfMonomialWitness k Ω)
    (hExistsStableToricRefinement : ExistsStableToricRefinement k Ω (normValuation Ω)) (hStabilityCriteria : StabilityCriteriaHold k Ω) (hTor : TorusInvariantGaussAndLocalMonomialization k Ω) : FlowStabilizationCorankZero k Ω :=
  flowStabilizationCorankZero_of_toric k Ω hAx hSA hUnitScaledCoeff hExistsStableToricRefinement hStabilityCriteria hTor fun hBig =>
    Desingularization.SemistableReduction.Charts.TrivialOnBase.existsToricRefinement_of_isTrivialOnBase fun c hc => NNReal.eq (by simpa using hBig.triv c hc)

end Desingularization.SemistableReduction.FormalFlows
