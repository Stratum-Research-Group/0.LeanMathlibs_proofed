import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltContractionOfHomogeneousIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.HomogeneousIdealNormOfLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryTubeCompatibility
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives in
theorem existsTiltContractionOfStableIdeal_of_lifts_and_moves (hL : ChartNormPowEqSupGenerators.{u}) (hLi : ExistsLiftOfBoundaryTubePoint.{u}) (hTor : HomogeneousComponentNormLe.{u}) (hB : BallRepsConnectedByMovesAndTorusUnits.{u})
    (hF : ExistsLiftsSameReductionOfSameGeometricCenter.{u}) (hS : StableNormConstAlongMoves.{u}) : ExistsTiltContractionOfStableIdeal.{u} :=
  existsTiltContractionOfStableIdeal_of_homogeneous (existsHomogeneousIdealNormEqPow_of_lifts hL hLi boundaryTube_compatible hTor) hB hF hS

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
