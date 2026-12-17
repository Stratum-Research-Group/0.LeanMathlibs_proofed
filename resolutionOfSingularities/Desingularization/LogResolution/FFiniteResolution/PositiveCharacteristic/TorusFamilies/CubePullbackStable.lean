import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.StablePullbackIdealOfCube
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubePullbackStable_of_chainProperties (hUniqueCubeCenter : ExistsUniqueCenterOfMemMonomialCube k) (hQP : CubePullbackIdeals k) (hF : ChainProperties k) (hK : PreservationProperties k) (hB : SubalgebraSpecProperties k) (hId : IdealSheafProperties k)
    (hIc : IntegralClosureProperties k) : CubePullbackStable k := by
  intro A B i ι _ v N hc
  refine ⟨fun J hJ => CubePullbackStable.isStable_pullbackIdeal_of_isCube hUniqueCubeCenter hQP hF hK hId hIc hc J hJ,
    fun J hJ hJc => CubePullbackStable.isCoherentIdeal_and_isCosupportedIn_pullbackIdeal hQP hc J hJ hJc, ?_⟩
  intro a
  exact ⟨CubePullbackStable.isStable_principalIdeal_of_isCube hUniqueCubeCenter hF hK hB hId hIc hc a, fun R' hR' => CubePullbackStable.mem_monomials_of_isCube hUniqueCubeCenter hc a R' hR'⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
