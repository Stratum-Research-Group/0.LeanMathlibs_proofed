import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NormalizedBlowupLogRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
universe u

def IsStarBlowupChart {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K)
    (η : Subalgebra k K) (w : components V (pullback X π₀) η → ℚ) (N : ℕ) (R R' : Subalgebra k K) : Prop :=
  IsLogRegular (pullback X π₀) R' ∧
  (∀ m' ∈ boundaryMonoid (pullback X π₀) R', ∃ m₁ ∈ boundaryMonoid (pullback X π₀) R, ∃ m₂ ∈ boundaryMonoid (pullback X π₀) R, IsUnitIn R' (m' * m₂ / m₁)) ∧
  ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratum (pullback X π₀) ρ ∧
    ¬ (components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ) ∧
    ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
      components (normalizedBlowup V (starIdeal V (pullback X π₀) η w N)) (pullback X π₀) R' = insert ξ' (components V (pullback X π₀) ρ) ∧
      ∀ m ∈ boundaryMonoid (pullback X π₀) R, (c : ℚ) * (ord (pullback X π₀) ξ' m : ℚ) = weightedOrderSum V (pullback X π₀) η w m

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
