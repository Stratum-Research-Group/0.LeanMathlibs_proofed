import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceCharacterOfChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A' : Subalgebra k K} {r : ℕ}
  {Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {P' : Ideal A'}
  {dd : ℕ} (κ : Submodule.span ℤ (unitFaceOfLocalization A' P' e Q') →ₗ[ℤ] (Fin dd → ℤ))

theorem faceLatticeMap_of_mem {x : Fin r → ℤ} (h : x ∈ unitFaceOfLocalization A' P' e Q') : faceLatticeMap κ x = κ (toSpan h) := by
  simp [faceLatticeMap, h]

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
