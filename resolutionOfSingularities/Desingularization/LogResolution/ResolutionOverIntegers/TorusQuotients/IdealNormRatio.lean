import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Real
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

theorem exists_isCenteredAt_of_mem_normSphere {F : EquivariantBoundaryVariety k K j} {x : LocalSeminorm k K} (hx : x ∈ F.normSphere) : ∃ R ∈ F.X, x.IsCentredAt R := hx.1.2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
