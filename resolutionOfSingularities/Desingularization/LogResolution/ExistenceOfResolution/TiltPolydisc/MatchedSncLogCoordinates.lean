import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedSncLogCoordinates
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsMatchedSncLogCoordinatesGivenEvalSeminorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : Prop := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsMatchedSncLogCoordinates V Λ kb

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedSncLogCoordinates
