import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPairOfLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartMonomialProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.GaussNormSupermultiplicativity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularityReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KunzStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.TubePointSetup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupCenterOfOpenLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.FrobeniusLiftFamilyExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationNearBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem toricChartMonomialProperties (hLF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatModRegularElement.{u}) (hFE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RegularOfFlatFormallyEtaleOverRegular.{0, u}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hLF hFE

theorem toricChartGaussNormSupermultiplicative (hLF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatModRegularElement.{u}) (hFE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RegularOfFlatFormallyEtaleOverRegular.{0, u}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartGaussNormSupermultiplicative Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartGaussNormSupermultiplicative_of_hypotheses Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.flatToricBoundaryHypothesesOfToricChart_of_flat_regular hLF hFE)

theorem radiusTorsorBlowupIsLogRegular_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) (hLF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatModRegularElement.{u})
    (hFE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hUc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsUnramifiedChartAfterLocalizing Λ) (hCr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartCriterionOfFG Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red s t φ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointStabilityAndDescent.radiusTorsorBlowupIsLogRegular_of_existsUnramifiedChart Λ p red s t φ hB hLF hFE hUc hCr

theorem existsZariskiChartAt (hFL : ∀ (p : ℕ) [Fact p.Prime], FlatPAdicLiftExists.{u} p) (hLocalTilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.LocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hN : ∀ (p : ℕ) [Fact p.Prime], PBasisSpreadsOut.{u} p) :
    OrderReductionOnBalls.ExistsZariskiChartAt Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.existsZariskiChartAt_of_pBasisSpreadsOut hFL hLocalTilt hK2 hN

theorem existsLogLiftAtBoundaryPoint : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsLogLiftAtBoundaryPoint Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.existsLogLiftAtBoundaryPoint Λ

theorem existsLiftNearOfMemBallOfSeparated : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PolydiscDataExistence.exists_lift_near_of_mem_ball_of_separated Λ

theorem seenMonomiallyOfCommonOpen_of_toricClosingProperties (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t) :
    OrderReductionOnBalls.SeenMonomiallyOfCommonOpen Λ t :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeTowerExtension.isSeenMonomiallyTransfers_of_logRegularLocusOpen hB hFN hT.existsPersistentMinimalExpansion hT.goodOpen

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LogPrincipalizationNearBoundary
