import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

noncomputable def rankModSpan {r : ℕ} (F : Set (Fin r → ℤ)) : ℕ := r - Module.finrank ℤ (Submodule.span ℤ F)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
