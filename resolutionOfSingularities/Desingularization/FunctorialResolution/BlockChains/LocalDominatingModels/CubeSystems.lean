import Desingularization.SemistableReduction.LocalDominatingModels.CubeSystems
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.EmbeddedCubes
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable)
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace CubeSystemExtension
noncomputable section

variable (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeOfEmpty k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.cubeSystem : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k where
  A S := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).B
  i h := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.mapOfSubset Fm h1 A h
  i_refl h f := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_injective Fm h1 A _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_mapOfSubset Fm h1 A h f)
  i_i h h' f := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_injective Fm h1 A _ (by rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_mapOfSubset, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_mapOfSubset, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_mapOfSubset])
  μ v hv := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A _).v ⟨v, hv⟩
  i_μ h v hv := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_injective Fm h1 A _ (by rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_mapOfSubset, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A _).ev, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A _).ev])
  cube {S T} h := by
    have hc : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.mapOfSubset Fm h1 A h).comp (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).j = (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).j := by
      ext x
      exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_injective Fm h1 A T (by rw [AlgHom.comp_apply, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_mapOfSubset, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).ej, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).ej])
    have H2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).B ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.mapOfSubset Fm h1 A h).comp (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).j) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).v
        (fun a => varExponent a.1) := by rw [hc]; exact (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).cube
    exact h2 A (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).B (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).B (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).j (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.mapOfSubset Fm h1 A h) ↥S ↥(T \ S) ↥T
      (sumSdiffEquiv h) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).v (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).v (fun a => varExponent a.1) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).cube H2
      (fun a => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_injective Fm h1 A T (by rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_mapOfSubset, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).ev, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).ev]; rfl))

end
end CubeSystemExtension

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.existsCubeSystem_of_cubeOfEmpty (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeOfEmpty k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCubeSystem k :=
  fun A => ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.cubeSystem Fm h1 h2 A, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_empty_cubeFrame Fm h1 A⟩

end Desingularization.SemistableReduction.Cubes
