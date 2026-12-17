import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CubeTorusCompatible
import Desingularization.SemistableReduction.SeriesFamilies.BallsPreservePoints
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem cubeTorusCompatible_of_perfectBaseField : CubeTorusCompatible k := Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible.cubeTorusCompatible_of_perfectBaseField k

theorem ballsPreservePoints_of_taylorBallProperties (hF : LogChartBallPresentationProperties k) (hK : CoeffPreservationProperties k) (hS : CoeffSpanProperties k) (hV : ValuativeCriterion k) (hP : SeminormPointProperties k) (hVar : NormalVarietyProperties k)
    (hI : CoherentIdealProperties k) (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) : BallsPreservePoints k :=
  CubeTorusCompatible.ballsPreservePoints_of_perfectBaseField k hF hK hS hV hP hVar hI hB hN

end Desingularization.SemistableReduction.BallFamilies
