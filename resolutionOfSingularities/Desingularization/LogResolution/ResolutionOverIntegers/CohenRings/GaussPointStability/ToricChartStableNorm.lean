import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartPropertyOfLaurentValues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableNormClosedMoveSup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.NearLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LocalizedToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem existsChartContainingClosedMoveCenters_of_toricChart (hChartDistanceIndependent : ChartLiftSeminorm.ChartDistanceIndependent k) (hX : ChartPointExtendsAlongChartMap.{u}) (hA : NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k) (hTS : HomogeneousEqSumLaurentMonomials k)
    (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) : ClosedMoveCenterChart.ExistsChartContainingClosedMoveCenters k := by
  have hO := existsLocalizedToricChartOfBlowup_of_toricChart k hB hA
  have hR := ChartLiftSeminorm.existsLiftNearOfMemBallOfSeparated_of_chartDistanceIndependent k hChartDistanceIndependent hX
  exact chartProperty_of_laurentPolynomialValueConstOnBall k hO hTS hLaurentConstOnBall hB hPt (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t) hM
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB) hR hX

theorem stableNormLocallyHomogeneousMax_of_toricChart (hChartDistanceIndependent : ChartLiftSeminorm.ChartDistanceIndependent k) (hX : ChartPointExtendsAlongChartMap.{u}) (hA : NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k) (hTS : HomogeneousEqSumLaurentMonomials k)
    (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) (hCJ : AdmissibleIdealMonomialGeneratorsAway k) (hZL : ToricChartLocalization.ClosedMoveOfLiftInBall k) (hMemAwayOfValuationLeOne : MemAwayOfValuationLeOne k) (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    (hPt : ValuativePointProperties k) : ClosedOpenMoves.StableNormLocallyHomogeneousMax k := by
  have hO := existsLocalizedToricChartOfBlowup_of_toricChart k hB hA
  have hR := ChartLiftSeminorm.existsLiftNearOfMemBallOfSeparated_of_chartDistanceIndependent k hChartDistanceIndependent hX
  exact stableNormLocallyHomogeneousMax_of_localizedToricChart k hX hO hTS hLaurentConstOnBall hR hCJ hZL hMemAwayOfValuationLeOne hM hB hPt

theorem closedMoveSupLeOfSameImage_of_toricChart (hChartDistanceIndependent : ChartLiftSeminorm.ChartDistanceIndependent k) (hX : ChartPointExtendsAlongChartMap.{u}) (hA : NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k) (hTS : HomogeneousEqSumLaurentMonomials k)
    (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) (hCJ : AdmissibleIdealMonomialGeneratorsAway k) (hZL : ToricChartLocalization.ClosedMoveOfLiftInBall k) (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) :
    ClosedMoveSupremum.ClosedMoveSupLeOfSameImage k := by
  have hO := existsLocalizedToricChartOfBlowup_of_toricChart k hB hA
  have hR := ChartLiftSeminorm.existsLiftNearOfMemBallOfSeparated_of_chartDistanceIndependent k hChartDistanceIndependent hX
  exact closedMoveSup_const_of_admissibleIdealMonomialGeneratorsAway k hX hO hTS hLaurentConstOnBall hR hCJ hZL hM hB hPt

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
