import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LevelFrameBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LevelFieldTranscendence
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable {Λ : Type u} [CommRing Λ]

theorem isUnitIn_pow {L : Type u} [Field L] [Algebra Λ L] {R : Subalgebra Λ L} {a : L} (ha : IsUnitIn R a) (n : ℕ) :
    IsUnitIn R (a ^ n) := by
  refine ⟨R.pow_mem ha.1 n, pow_ne_zero n ha.2.1, ?_⟩
  rw [← inv_pow]
  exact R.pow_mem ha.2.2 n

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
