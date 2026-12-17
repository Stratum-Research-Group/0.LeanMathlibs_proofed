import Desingularization.SemistableReduction.SeriesFamilies.CubeTorusBalls
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallsPreservePoints
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeTorusCompatible
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeTorusCompatible_of_perfectBaseField : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible k := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.cubeTorusCompatible_of_perfectBaseField k

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ballsPreservePoints_of_taylorBallProperties (hF : LogChartBallPresentationProperties k) (hK : CoeffPreservationProperties k) (hS : CoeffSpanProperties k) (hV : ValuativeCriterion k) (hP : SeminormPointProperties k) (hVar : NormalVarietyProperties k)
    (hI : CoherentIdealProperties k) (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallsPreservePoints k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeTorusCompatible.ballsPreservePoints_of_perfectBaseField k hF hK hS hV hP hVar hI hB hN

end Desingularization.SemistableReduction.BallFamilies
