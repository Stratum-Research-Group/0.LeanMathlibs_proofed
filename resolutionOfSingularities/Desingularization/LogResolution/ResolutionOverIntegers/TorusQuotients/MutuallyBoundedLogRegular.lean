import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomiallyBounded
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MutualBoundedness
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem isLogRegular_of_isStrictNormalCrossingsPrincipal {π : IdealSheaf Λ K} {R : Subalgebra Λ K} (h : IsStrictNormalCrossingsPrincipal π R) : IsLogRegular π R := by
  obtain ⟨⟨C, -⟩, -⟩ := h
  exact ⟨C⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MutualBoundedness
