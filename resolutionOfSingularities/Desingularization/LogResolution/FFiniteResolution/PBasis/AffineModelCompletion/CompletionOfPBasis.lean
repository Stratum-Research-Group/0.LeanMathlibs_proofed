import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.ApproximationCompletionComparison
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.AdicSeries
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.ApproxRingHomToSeries
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.ChartCompletionRegular
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.ChartOfCompletionData
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionResidueBasis

universe u

theorem completionOfPBasisLemmasAndResidueBasis (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CompletionOfPBasisLemmasAndResidueBasis.{u} p :=
  fun _hFP _hPF _hInj _hCC _hRL _hDen hK2 _hL _hLA hCond _hCI hU =>
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.comparisonOfApproxAndCompletion (p := p)
      (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.adicApproxByCenterWithUnitFactors_of_existsApproxRingHomToSeries (p := p) hU.1 (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow.existsApproxRingHomToSeries (p := p)))
      (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity.chartCompletionIsRegular (p := p)) hCond (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.existsChartOfCompletionData_of_residueLift (p := p) hK2)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionResidueBasis
