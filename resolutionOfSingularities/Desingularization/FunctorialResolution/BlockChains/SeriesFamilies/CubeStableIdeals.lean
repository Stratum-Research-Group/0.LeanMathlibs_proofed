import Desingularization.SemistableReduction.SeriesFamilies.CubeStableIdeals
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableIdealPullback
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeStableIdealsPullback (hCubePointLiesOverUniquePoint : CubePointLiesOverUniquePoint k) (hQP : CubePullbackIdeals k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hK : CoeffPreservationProperties k) (hB : SubalgebraSpectrumProperties k) (hId : CoherentIdealProperties k)
    (hIc : IntegralClosureProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeStableIdealsPullback k := by
  intro A B i ι _ v N hc
  refine ⟨fun J hJ => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeStableIdealsPullback.isStable_pullAlong_of_isStable hCubePointLiesOverUniquePoint hQP hF hK hId hIc hc J hJ,
    fun J hJ hJc => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeStableIdealsPullback.isCoherentIdeal_and_isCosupportedIn_pullAlong hQP hc J hJ hJc, fun a => ?_⟩
  exact ⟨_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeStableIdealsPullback.isStable_principalIdeal_cubeVar hCubePointLiesOverUniquePoint hF hK hB hId hIc hc a, fun R' hR' => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeStableIdealsPullback.cubeVar_mem_monomials hCubePointLiesOverUniquePoint hc a R' hR'⟩
end Desingularization.SemistableReduction.BallFamilies
