import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def LogCoordinates.monomial {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (a : Fin C.r → ℤ) : K :=
  ((∏ i, C.e i ^ a i : Kˣ) : K)

def LogCoordinates.IsMonoidIdeal {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (E : Set (Fin C.r → ℤ)) : Prop :=
  E ⊆ C.Q ∧ ∀ a ∈ E, ∀ b ∈ C.Q, a + b ∈ E

def LogCoordinates.monomialSpan {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (E : Set (Fin C.r → ℤ)) : Set K :=
  spanIn R (C.monomial '' E)
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
