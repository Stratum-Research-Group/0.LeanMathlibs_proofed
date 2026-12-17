import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitMonomialArithmetic
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ R) (hy : y ∈ spanIn R S) :
    x * y ∈ spanIn R S := by
  unfold spanIn at *
  exact Submodule.smul_mem _ (⟨x, hx⟩ : R) hy

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ spanIn R S) (hy : y ∈ spanIn R S) :
    x + y ∈ spanIn R S := by
  unfold spanIn at *
  exact Submodule.add_mem _ hx hy

theorem sum_mem_spanIn {R : Subalgebra k K} {S : Set K} {ι : Type*} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, f i ∈ spanIn R S) : (∑ i ∈ t, f i) ∈ spanIn R S := by
  unfold spanIn at *
  exact Submodule.sum_mem _ h

theorem sub_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ spanIn R S) (hy : y ∈ spanIn R S) :
    x - y ∈ spanIn R S := by
  unfold spanIn at *
  exact Submodule.sub_mem _ hx hy

theorem unitMonomial_sub_eq_inv {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) = (unitMonomial e (b - a))⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← unitMonomial_add, show a - b + (b - a) = 0 by abel, unitMonomial_zero])
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction
