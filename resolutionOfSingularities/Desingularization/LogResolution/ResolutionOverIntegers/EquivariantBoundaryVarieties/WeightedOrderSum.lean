import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricLogChartMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isChartPoint_of_mem {V : PointSpace k K} (hV : IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V) : IsChartPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := (isOpenSubspace_self hV).2 R hR
  exact ⟨A, hA, hRA⟩

section
variable {V : PointSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K} {w : components V π η → ℚ}

theorem weightedOrderSum_congr {x x' : K} (h : ∀ ξ : components V π η, ord π ξ.1 x = ord π ξ.1 x') :
    weightedOrderSum V π η w x = weightedOrderSum V π η w x' := by
  unfold weightedOrderSum
  exact finsum_congr fun ξ => by rw [h ξ]

theorem weightedOrderSum_pow (hfin : (components V π η).Finite) {m : K} (n : ℕ)
    (h : ∀ ξ : components V π η, ord π ξ.1 (m ^ n) = n * ord π ξ.1 m) :
    weightedOrderSum V π η w (m ^ n) = n * weightedOrderSum V π η w m := by
  have : Finite (components V π η) := hfin.to_subtype
  unfold weightedOrderSum
  rw [mul_finsum _ _]
  exact finsum_congr fun ξ => by rw [h ξ]; push_cast; ring

theorem weightedOrderSum_pos (hfin : (components V π η).Finite) (hw : ∀ ξ, 0 < w ξ) {m : K}
    (h : ∀ ξ : components V π η, 0 ≤ ord π ξ.1 m) (hpos : ∃ ξ : components V π η, 0 < ord π ξ.1 m) :
    0 < weightedOrderSum V π η w m := by
  haveI : Fintype (components V π η) := hfin.fintype
  unfold weightedOrderSum
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨ξ, hξ⟩ := hpos
  exact Finset.sum_pos' (fun ξ _ => mul_nonneg (hw ξ).le (by exact_mod_cast h ξ))
    ⟨ξ, Finset.mem_univ _, mul_pos (hw ξ) (by exact_mod_cast hξ)⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
