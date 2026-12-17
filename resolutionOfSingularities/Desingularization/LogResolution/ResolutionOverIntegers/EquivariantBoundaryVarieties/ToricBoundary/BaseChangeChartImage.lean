import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRing
open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

def adjoinMonomials {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
    [IsScalarTower k K K'] (A : Subalgebra k K) {n : ℕ} (Q' : AddSubmonoid (Fin n → ℤ)) (e' : Fin n → K'ˣ) :
    Subalgebra k K' :=
  Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {f | ∃ q ∈ Q', f = unitMonomial e' q})

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {A : Subalgebra k K}

theorem algebraMap_mem_mapToExtensionField {a : K} (ha : a ∈ A) : algebraMap K K' a ∈ (mapToExtensionField (K' := K') A) :=
  ⟨a, ha, rfl⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
