import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogCoordinateBall
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallPresentation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballProperties_of_taylorMap_logChart (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hLogCoordIsPBasis : LogCharts.LogCoordIsPBasis k) (hMonomialDivUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hLogChartTaylorMapExistsUnique : LogCharts.LogChartTaylorMapExistsUnique k)
    (hCG : LogCharts.LogChartPointHasLogCoord k) (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hSerB : PowerSeriesHomExtensionLaws k) : BallTranslationProperties k where
  pt := LogCoordinateSystems.forall_exists_isLogCoordinateSystem_and_isLogTaylorTranslation_iff k hTP hLogCoordIsPBasis hMonomialDivUnitMulMonomial
  chart := LogCoordinateSystems.exists_preserves_isLogCoordinateSystem_of_isLogChart k hLogChartTaylorMapExistsUnique hCG hTP hMonomialDivUnitMulMonomial hB hK
  into := LogCoordinateSystems.forall_hasCoeffsIn_of_mem_spec_normalization k hK hB
  deg := LogCoordinateSystems.forall_coeff_subst_mem_spanIn_coeff_degree_le k
  ex := BallTranslations.forall_exists_isGroupLaw_ball_expansion k hSerB
  sep := BallTranslations.forall_generatesOverPthPowers_sumElim k
  coef := BallTranslations.forall_coeff_expansion_eq_pow_degree_mul k hSerB
  pres_iff := BallTranslations.forall_isBallPresentation_iff_exists_isBallTranslation k
  rel := BallTranslations.forall_exists_isReparametrization_expansion_eq_subst k hSerB

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
