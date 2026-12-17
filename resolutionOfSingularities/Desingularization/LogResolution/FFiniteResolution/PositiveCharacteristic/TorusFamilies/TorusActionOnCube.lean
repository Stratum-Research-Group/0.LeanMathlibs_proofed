import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusActionOnCubePositiveCharacteristic
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslationPreservesPoints
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem torusActsOnCube : TorusActsOnCube k :=
  TorusActsOnCube.torusActsOnCube_of_finiteCharPos k

theorem ballsPreservePoints_of_ballTranslationProperties (hF : BallTranslationProperties k) (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k) (hV : ValuativeCriterion k) (hP : ValuativePointProperties k) (hVar : VarietyProperties k)
    (hI : IdealSheafProperties k) (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) : BallsPreservePoints k :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusActsOnCube.ballsPreservePoints_of_ballTranslationProperties k hF hK hS hV hP hVar hI hB hN

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
