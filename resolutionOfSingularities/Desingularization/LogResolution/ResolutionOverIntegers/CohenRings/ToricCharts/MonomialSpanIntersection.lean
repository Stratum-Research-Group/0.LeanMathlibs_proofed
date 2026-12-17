import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def MonomialSpanInterSubset : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) (R : Subalgebra Λ K) (C : LogCoordinates R (π R)),
    IsChartPoint R → ¬ IsUnit (p : Λ) → (p : K) ∈ π R → (∀ i, algebraMap Λ K (t i) ∈ π R) → (IsPrincipalAt π R ∨ IsSncAt π R) →
    π R ⊆ R → ∀ E E' : Set (Fin C.r → ℤ), C.IsMonoidIdeal E → C.IsMonoidIdeal E' →
  C.monomialSpan E ∩ C.monomialSpan E' ⊆ C.monomialSpan (E ∩ E')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
