import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BaseIdealsOfComponentBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.HomogeneousComponentNorm
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ExistsDescentOfBallConstTiltIdeal

theorem existsBaseIdealOfTiltIdeal (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : TiltIdealCorrespondence.ExistsBaseIdealOfTiltIdeal p Λ kb :=
  existsBaseIdealOfTiltIdeal_of_homogeneousComponentNormLe p Λ kb fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ eqv _ _ _ _ yy => ChartFractions.PointSupport.HomogeneousComponentNorm.homogeneousComponentNormLe eqv yy

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ExistsDescentOfBallConstTiltIdeal
