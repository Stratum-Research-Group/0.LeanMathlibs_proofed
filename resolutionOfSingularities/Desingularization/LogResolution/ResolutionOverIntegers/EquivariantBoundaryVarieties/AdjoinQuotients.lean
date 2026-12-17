import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionLocalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem idealSheaf_subset_of_isCoherentIdeal {W : PointSpace k L} {J : IdealSheaf k L} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J) {R : Subalgebra k L}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨⟨s, -, -, hsc, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hsc A hA) (by rw [hWs]; exact Set.subset_biUnion_of_mem hA)
  rw [hJS R hRA]
  exact ToricExtensionRegularity.spanIn_subset_self (fun x hx => le_of_mem_spec hRA (hSA hx))

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart
