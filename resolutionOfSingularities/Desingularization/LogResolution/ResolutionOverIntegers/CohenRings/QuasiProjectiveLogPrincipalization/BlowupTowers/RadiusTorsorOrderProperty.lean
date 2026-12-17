import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.IdealMonomialOnTorsorResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorCondition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LiftToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OrderReductionOnTorusFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallGrowthOfOrderPremises
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzBoundLtOne
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SupNextLevelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OrderAtOfTowerSupBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.NotMemCoordinateIdealAddSq
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PrincipalDivisorFinite
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.InvariantIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorPullUp
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BoundaryNormOfUntiltRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OrderReductionOnRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallLiftToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FiniteNormalizationCase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.WideWindowMonomiality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem radiusTorsorOrderProperty_of_ballChart (hC : LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ) (hG : BallPropertyOfOrderPremises Λ p κ red s t φ)
    (hTR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfPrincipalBoundary Λ t) (htg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RadiusTorsorIsLogRegular Λ t) : IdealMonomialOnTorsorResolutionOfWideWindow Λ p κ red s t φ := by
  intro hB
  have hZ : ExistsZariskiChartAt Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.existsZariskiChartAt Λ
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  haveI : IsDomain Λ := hB.isDomain
  haveI : IsNoetherianRing Λ := hB.isNoetherianRing_of_frobeniusLiftBase
  haveI : CharZero Λ := hB.charZero
  haveI : Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) := ⟨BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hB hFN⟩
  have hT0 : InitialTorsorConditionOnTorusFrames Λ p κ red s t φ :=
    torsorCondition_of_passesToRadiusTorsor Λ p κ red s t φ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ hB hFN)
      (BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) hTR
      (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToRadiusTorsor_of_chartAxioms Λ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN)
        (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.normalizationInvariant Λ hB hFN)
        (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToOpenModel_of_chartAxioms Λ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN)))
      (radiusTorsorOverSncDomain_of_radiusTorsorIsLogRegular Λ p κ red s t φ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hB)
        (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.normalizationInvariant Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) htg)
      (existsLiftToRadiusTorsor_of_radiusTorsorIsLogRegular Λ p κ red s t φ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hB)
        (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.normalizationInvariant Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB) htg)
  have hCM : MonomialEqProdChartCoordMulUnit Λ p κ red s t φ :=
    monomialEqProdChartCoordMulUnit Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.logCoordIsUnitOrPrime Λ)
  have hO1 : OrderReductionOnTorusFrames Λ p κ red s t φ :=
    orderReductionOnTorusFrames_of_supBounds Λ p κ red s t φ (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB) (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB)
      (ballSubsetNextLevelBall_of_ballPropertyOfOrderPremises Λ p κ red s t φ hG) (schwarzBoundOnClosedBallsLtOne Λ p κ red s t φ) (supNextLevelLeMax_of_monomialEqProdChartCoordMulUnit Λ p κ red s t φ hCM hZ)
      (orderAtOfTowerSupBounds_of_existsMonomialFactor Λ p κ red s t φ (principalDivisorIsFinite_of_zariskiChartAt Λ p κ red s t φ hZ) (notMemCoordinateIdealAddSqOfGrowthOne Λ p κ red s t φ))
  exact idealMonomialOnTorsorResolution_of_initialTorsorCondition Λ p κ red s t φ hT0 (orderReductionOnRadiusTorsorFrames_of_liftedPointInBall Λ p κ red s t φ hC) hO1
    (invariantIdeals_stableUnderPullback Λ p κ red s t φ hFN) (pullUpAlongRadiusTorsor Λ) (boundaryNormEqOfUntiltRestrictsTo Λ p κ red s t φ) hB

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
