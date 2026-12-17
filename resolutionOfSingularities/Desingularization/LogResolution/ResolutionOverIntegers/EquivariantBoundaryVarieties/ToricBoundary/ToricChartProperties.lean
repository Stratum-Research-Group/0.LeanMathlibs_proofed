import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable (k : Type u) [CommRing k]

def ExistsLogCoordOfLogChart (T : ToricLogChart.EtaleChartStructure k) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K]
  (π : IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
  (W : Fin d → K) (a₀ : Fin r → ℤ), ToricLogChart.IsToricLogChart T π A e Q y W a₀ → ∀ R ∈ spec A,
  (1 : K) ∉ spanIn R (π R) →
  ∃ (C : LogCoordinates R (π R)) (φ : (Fin r → ℤ) →+ (Fin C.r → ℤ)), Function.Surjective φ ∧ C.Q = Q.map φ ∧
    (∀ a ∈ Q, φ a = 0 ↔ IsUnitIn R (Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial e a)) ∧ ∀ a, IsUnitIn R (Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial e a / Desingularization.LogResolution.BirationalAlgebra.LogCharts.laurentMonomial C.e (φ a))

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
