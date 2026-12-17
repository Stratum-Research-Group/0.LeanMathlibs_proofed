import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LocalPrincipalization.NormalizedBlowupOfVariety
namespace Desingularization.LogResolution.BirationalAlgebra.NormalizedBlowupChart

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Desingularization.LogResolution.BirationalAlgebra

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {B R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec B) : B ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt B p

end Desingularization.LogResolution.BirationalAlgebra.NormalizedBlowupChart
