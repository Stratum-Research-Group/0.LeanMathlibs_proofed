import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.OpenBallShadow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartLiftsOfBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u
theorem supremumEqIdealNorm_of_normLeOnClosedBallOfOpenBall (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hFN : FiniteNormalization Λ)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u}) (hWin : ChartLiftSupremum.NormLeOnClosedBallOfOpenBall Λ)
    (hT5 : ClosedBallSubsetOfWindowPremises Λ p κ red s t φ) : HasSupremumEqIdealNormOnMoveClosedSet Λ p κ red s t φ :=
  hasSupremumEqIdealNormOnMoveClosedSet_of_finiteNormalization Λ p κ red s t φ hFN hZ hX hWin (openBallShadowExists_of_closedBallSubset Λ p κ red s t φ hFN hT5)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
