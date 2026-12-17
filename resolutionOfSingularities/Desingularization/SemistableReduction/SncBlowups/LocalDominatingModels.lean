import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.CubeLocalUniformization
namespace Desingularization.SemistableReduction.SingularLocusIdeals
universe u
theorem hasLocalDominatingModelsUpToDim_of_allChartsOfCube {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (h : AllChartsOfCubeLocalUniformization k) (hL : LocalPrincipalizationOrCube k n) :
    Desingularization.SemistableReduction.Cubes.HasLocalDominatingModelsUpToDim k n := h n hL
end Desingularization.SemistableReduction.SingularLocusIdeals
