import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.HomogeneousSpan
universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.homogeneousElementsSpan {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A) (𝔭 : Ideal A) : Ideal A :=
  Ideal.span {a | (∃ c, a ∈ 𝒜 c) ∧ a ∈ 𝔭}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedParameters.HomogeneousSpan
