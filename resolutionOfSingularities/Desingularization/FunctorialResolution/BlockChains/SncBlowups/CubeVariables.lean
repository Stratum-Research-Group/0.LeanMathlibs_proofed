import Desingularization.SemistableReduction.SncBlowups.CubeVariables
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LocalRefinement
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.CubeLocalUniformization
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.Cubes.LogNorm Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable logRadiusBound)
universe u

namespace ExistsModelNearClassOfCube
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsModelNearClassOfCube.existsIdealSeeingOfSmaller_frame_of_empty (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k) {m : ℕ} (h : (Y.A ∅).ExistsIdealSeeingOfSmaller m 0) (S : Finset Desingularization.Patching.Variable) :
    (Y.A S).ExistsIdealSeeingOfSmaller m S.card := by
  intro B hB
  apply h B
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.dim_frame_eq_dim_frame_empty Fm Y S, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.rank_frame_eq_rank_frame_empty_add_card Fm Y S] at hB
  rcases hB with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega, h3⟩

end ExistsModelNearClassOfCube
end Desingularization.SemistableReduction.SingularLocusIdeals
