import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtBoundaryPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DifferentialFractionRepresentation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {A : Subalgebra Λ K}

theorem le_localizationAt (p : Ideal A) : A ≤ localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DifferentialFractionRepresentation
