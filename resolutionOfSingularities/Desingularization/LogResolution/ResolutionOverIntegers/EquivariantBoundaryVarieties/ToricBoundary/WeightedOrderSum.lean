import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
universe u

def weightAtLeastMonomials {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (V : PointSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K)
    (w : components V π η → ℚ) (N : ℕ) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : Set K :=
  {x | ∃ a ∈ Q, x = laurentMonomial e a ∧ (N : ℚ) ≤ weightedOrderSum V π η w (laurentMonomial e a)}

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K}
  {V : PointSpace k K} {η : Subalgebra k K}

theorem mem_boundaryMonoid_of_mem_components (hI : IdealSheafProperties k) (hGS : IsGoodLogSetting X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    {m : K} (hm : m ∈ boundaryMonoid (pullback X π₀) R) (ξ : components V (pullback X π₀) η) : m ∈ boundaryMonoid (pullback X π₀) ξ.1 :=
  boundaryMonoid_pullback_subset_of_le hI hGS hR ξ.2.1 (hRη.trans ξ.2.2.1) hm

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
