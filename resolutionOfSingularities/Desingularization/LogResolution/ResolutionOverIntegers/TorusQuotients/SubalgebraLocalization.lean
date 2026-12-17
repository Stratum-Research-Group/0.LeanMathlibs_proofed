import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialIdealLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialIdealLocalization
