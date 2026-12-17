import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

universe u

variable {k : Type u} [CommRing k]

theorem monomial_sum {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) {ι : Type} (s : Finset ι) (f : ι → Fin r → ℤ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (∑ i ∈ s, f i) = ∏ i ∈ s, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, monomial_add, ih]

theorem isUnitIn_prod {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitIn R (f i)) : IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isUnitIn_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isUnitIn_of_isMonomialGenerator_of_le {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {π : IdealSheaf k K} {ξ η : Subalgebra k K} {g m : K}
    (hg : IsMonomialGenerator π ξ g) (hm : m ∈ boundaryMonoid π ξ) (hle : ξ ≤ η) (hu : IsUnitIn η g) : IsUnitIn η m := by
  obtain ⟨n, hn⟩ := hg.2.2 m hm
  have h0 := ne_zero_of_isMonomialGenerator hg
  have : m = m / g ^ n * g ^ n := by field_simp
  rw [this]
  exact isUnitIn_mul (isUnitIn_mono hle hn) (isUnitIn_pow hu n)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
