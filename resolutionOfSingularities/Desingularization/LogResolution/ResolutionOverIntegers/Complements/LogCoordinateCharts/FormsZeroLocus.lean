import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientCharts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapSubalgebraDominance
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {Λ : Type u} [CommRing Λ]

theorem spanIn_subset_spanIn_of_le {K : Type u} [Field K] [Algebra Λ K] {R0 R : Subalgebra Λ K} (h : R0 ≤ R) {S : Set K} :
    spanIn R0 S ⊆ spanIn R S := by
  intro x hx
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy =>
    have e : r • y = (⟨r, h r.2⟩ : R) • y := rfl
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ hy

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
