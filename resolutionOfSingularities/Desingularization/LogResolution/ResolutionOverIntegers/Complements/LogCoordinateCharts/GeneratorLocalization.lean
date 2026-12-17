import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorGenericPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Submodule
universe u
variable {Λ : Type u} [CommRing Λ]

theorem spanIn_subset {K : Type u} [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {S : Set K} (h : S ⊆ R) :
    spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem r.2 a

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
