import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SupremumConstancyOfChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SupremumInvarianceOfIsometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.UntiltTubePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubePointsWithSameIdealNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.OpenMoveSymmetry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveOfChartSimilarity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MonotoneOnBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveIsometryOfNormalForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormOnChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BoundaryPointDelta
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveInvariantSupremum
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem moveIsometryOnChartData (hExistsLiftNear : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) : MoveIsometryOnChartData Λ p κ red s t φ := fun hB =>
  have hNV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hB (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB)
  moveIsometryOnChartData_of_moveNormalForm Λ p κ red s t φ (tubePointsLiftUnderPointHyp Λ p κ red s t φ) (ballReadOfResidueStandingHyp_of_existsLiftNear Λ p κ red s t φ hExistsLiftNear hNV)
    (untiltPointsInTubeUnderPointHyp Λ p κ red s t φ) (moveNormalFormOnChartDataUnderPointHyp Λ p κ red s t φ hExistsLiftNear hNV) (moveOfChartSimilarityUnderPointHyp Λ p κ red s t φ) hB

theorem supInvariantUnderMovesOnChartData (hExistsLiftNear : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hCP : TiltIdealTransfer.CoordIsUnitOrPrime Λ) : SupInvariantUnderMovesOnChartData Λ p κ red s t φ := fun hB =>
  supInvariantUnderMovesOnChartData_of_moveIsometry Λ p κ red s t φ (moveIsometryOnChartData Λ p κ red s t φ hExistsLiftNear) (ballEqOfMemBall_of_existsLiftNearOfMemBall Λ p κ red s t φ hExistsLiftNear)
    (monotoneOnBalls_of_finiteNormalization Λ p κ red s t φ (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB) hCP) (monomialNormConstantAlongMove Λ p κ red s t φ)
    (isOpenMoveSymmetric Λ p κ red s t φ) (existsTubePointWithSameIdealNorms Λ p κ red s t φ) (memTubeOfMemBall Λ p κ red s t φ) hB

theorem supTConstAlongOpenMovesOfLevel_of_chartData (hExistsLiftNear : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hCP : TiltIdealTransfer.CoordIsUnitOrPrime Λ) (hTau : ChartLocalExpansionDataExistsOfWindow Λ p κ red s t φ) :
    TiltIdealTransfer.SupTConstAlongOpenMovesOfLevel Λ p κ red s t φ := fun hB =>
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.supTConstAlongOpenMovesOfLevel_of_chartData Λ p κ red s t φ (supInvariantUnderMovesOnChartData Λ p κ red s t φ hExistsLiftNear hCP) hTau (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.existsDeltaAtBoundaryPoints p Λ κ)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB))
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) hB

theorem supTConstAlongOpenMovesOfLevel_of_gradedData (hExistsLiftNear : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hCP : TiltIdealTransfer.CoordIsUnitOrPrime Λ) (hTau : GradedLocalExpansionDataExistsOfWindow Λ p κ red s t φ) :
    TiltIdealTransfer.SupTConstAlongOpenMovesOfLevel Λ p κ red s t φ :=
  supTConstAlongOpenMovesOfLevel_of_chartData Λ p κ red s t φ hExistsLiftNear hCP fun hB K K' _ _ _ _ _ _ _ _ F₀ N l X' O _ _ _ Vp h1 h2 h3 h4 V T r₀ h5 =>
    hasChartLocalExpansionDataOnBoundary_of_graded (hTau hB K K' F₀ N l X' O Vp h1 h2 h3 h4 V T r₀ h5)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.MoveInvariantSupremum
