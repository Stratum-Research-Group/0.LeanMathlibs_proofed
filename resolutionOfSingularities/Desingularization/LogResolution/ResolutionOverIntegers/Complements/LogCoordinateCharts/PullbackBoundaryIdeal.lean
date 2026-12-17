import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CompositeLocalSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
universe u

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [CharZero Λ]

def imageOfSet {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (η : Subalgebra Λ L)
    (ρ : η →ₐ[Λ] L') (S : Set L) : Set L' := (fun x : η => ρ x) '' (Subtype.val ⁻¹' S)

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
