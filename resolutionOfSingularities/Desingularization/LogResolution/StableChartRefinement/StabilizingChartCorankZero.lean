import Desingularization.LogResolution.StableChartRefinement.CorankZeroToricRefinement
import Desingularization.LogResolution.ValuationCharts.TrivialValuationCharts
universe u
namespace Desingularization.LogResolution.PushedBall
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem stabilizingChartTheoremCorankZero_of_torusInvariant (hAx : FormalFlowRadiusProperties k Ω) (hSA : ScaledCoeffsIntegralOfStable k Ω) (hUnitScaledCoeff : ExistsScaledCoeffUnitOfMonomialWitness k Ω)
    (hExistsStableToricRefinement : ExistsStableRefinementOfCorankZero k Ω (normValuation Ω)) (hStabilityCriteria : StabilityProperties k Ω) (hTor : TorusInvariantIsGaussExtension k Ω) : StabilizingChartTheoremCorankZero k Ω :=
  stabilizingChartTheoremCorankZero_of_toricRefinement k Ω hAx hSA hUnitScaledCoeff hExistsStableToricRefinement hStabilityCriteria hTor fun hBig =>
    Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.toricRefinement_of_isTrivialOn fun c hc => NNReal.eq (by simpa using hBig.triv c hc)

end Desingularization.LogResolution.PushedBall
