import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.EtaleLogChartCoordSystem
import Desingularization.SemistableReduction.SeriesFamilies.BallReparametrization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem taylorBall_of_logChartTaylor (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hLogCoordSepTrBasis : LogCharts.LogCoordSeparatingTranscendenceBasis k) (hMonomialDivisorUnitMul : LogCharts.MonomialDivisorUnitTimesMonomial k) (hLogChartTaylorExistsUnique : LogCharts.LogChartTaylorExistsUnique k)
    (hCG : LogCharts.LogChartPointHasLogCoord k) (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hSerB : DeformationExtensionProperties k) : LogChartBallPresentationProperties k where
  pt := LogCoordinateSystems.forall_exists_isLogCoordSystem_and_iff_isLogTranslation k hTP hLogCoordSepTrBasis hMonomialDivisorUnitMul
  chart := LogCoordinateSystems.exists_preservesCoeffs_isLogCoordSystem_of_isEtaleLogChart k hLogChartTaylorExistsUnique hCG hTP hMonomialDivisorUnitMul hB hK
  into := LogCoordinateSystems.forall_hasCoeffsIn_of_mem_spec_normalize k hK hB
  deg := LogCoordinateSystems.forall_coeff_subst_mem_spanIn_lowerDegree k
  ex := BallPresentations.forall_exists_isBallTranslation_isGroupLaw k hSerB
  sep := BallPresentations.forall_isSeparablyGenerated_sumElim k
  coef := BallPresentations.coeff_expand_of_deformationExtensionProperties k hSerB
  pres_iff := BallPresentations.forall_isBallPresentation_iff_exists_logCoord k
  rel := BallPresentations.exists_isReparametrization_of_deformationExtensionProperties k hSerB

end Desingularization.SemistableReduction.BallFamilies
