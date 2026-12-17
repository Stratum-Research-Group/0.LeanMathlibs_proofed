import Desingularization.SemistableReduction.SncBlowups.LocalDominatingModels
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.CubeLocalUniformization
namespace Desingularization.SemistableReduction.SingularLocusIdeals
universe u
theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.hasLocalDominatingModelsUpToDim_of_allChartsOfCube {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (h : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.AllChartsOfCubeLocalUniformization k) (hL : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalPrincipalizationOrCube k n) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.HasLocalDominatingModelsUpToDim k n := h n hL
end Desingularization.SemistableReduction.SingularLocusIdeals
