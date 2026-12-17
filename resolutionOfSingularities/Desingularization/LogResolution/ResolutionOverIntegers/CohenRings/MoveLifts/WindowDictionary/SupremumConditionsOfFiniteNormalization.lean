import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltCentersOfBlowupPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BlowupOffBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartLiftsOfBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.SupremumIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormBoundOnClosedBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PrincipalMonomialNormOnClosedBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.MonomialIdealNormOnClosedBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumPowerOfHomogeneousNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.SupremumOnClosedBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem blowupPointIsCenterOfUntiltPoint_of_finiteNormalization (hFN : FiniteNormalization Λ) : HasUntiltCenterOfBlowupPoint Λ p κ red s t φ := hasUntiltCenterOfBlowupPoint_of_finiteNormalization Λ p κ red s t φ hFN

theorem blowupOffBoundaryIsSncPrincipal : BlowupOffBoundaryIsSncPrincipal Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.blowupOffBoundaryIsSncPrincipal Λ

theorem untiltIdealNormLeSupremum_of_finiteNormalization (hFN : FiniteNormalization Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u}) :
    HasUntiltIdealNormLeSupremum Λ p κ red s t φ :=
  hasUntiltIdealNormLeSupremum_of_finiteNormalization Λ p κ red s t φ hFN hZ hX

theorem supremumEqIdealNormOfMoveClosedSet_of_closedBallSubset (hFN : FiniteNormalization Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u})
    (hT5 : ClosedBallSubsetOfWindowPremises Λ p κ red s t φ) : HasSupremumEqIdealNormOnMoveClosedSet Λ p κ red s t φ :=
  supremumEqIdealNorm_of_normLeOnClosedBallOfOpenBall Λ p κ red s t φ hFN hZ hX (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ClosedBallNormBound.normLeOnClosedBallOfOpenBall Λ) hT5

theorem supremumConstantOnClosedBall_of_finiteNormalization (hFN : FiniteNormalization Λ) (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hCP : CoordIsUnitOrPrime Λ) :
    HasSupremumConstantOnClosedBall Λ p κ red s t φ := fun hB =>
  closedBall_of_valuativePointProperties Λ p κ red s t φ hBR (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB)
    (principalMonomialNormConstOnClosedBall_of_finiteNormalization Λ p κ red s t φ hFN hCP) hB

theorem supremumIsPowerOfHomogeneousIdealNorm_of_torusTwist (hA0 : SupremumOnChart Λ p κ red s t φ) (hTw : SupremumInvariantUnderTorusTwist Λ p κ red s t φ) (hFN : FiniteNormalization Λ) :
    HasSupremumPowOfHomogeneousIdealNorm Λ p κ red s t φ :=
  SupremumPowerHomogeneousNorm.hasSupremumPowOfHomogeneousIdealNorm_of_finiteNormalization Λ p κ red s t φ hA0 hTw hFN

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.SupremumOnClosedBall
