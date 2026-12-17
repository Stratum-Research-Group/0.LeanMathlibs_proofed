import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousImagePoint
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.BlowupSpaceNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
  (η : Subalgebra k K)

theorem spanIn_subset {R : Subalgebra k K} (hR : R ≤ η) {S : Set K} (hS : S ⊆ η) : spanIn R S ⊆ η := by
  intro z hz
  unfold spanIn at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact η.zero_mem
  | add x y _ _ hx hy => exact η.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact η.mul_mem (hR a.2) hx

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
