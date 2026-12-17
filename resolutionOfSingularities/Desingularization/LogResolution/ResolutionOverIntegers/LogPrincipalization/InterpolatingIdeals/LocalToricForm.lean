import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def laurentMonomials (G : Set K) : Set K :=
  {x | ∃ n ∈ Submonoid.closure G, ∃ d ∈ Submonoid.closure G, d ≠ 0 ∧ x = n / d}

def adjoinLaurentMonomials (B₀ : Subalgebra Λ K) (G : Set K) (R' : Subalgebra Λ K) : Subalgebra Λ K :=
  Algebra.adjoin Λ ((B₀ : Set K) ∪ (laurentMonomials G ∩ (R' : Set K)))

def IsLocalToricForm (B₀ : Subalgebra Λ K) (G : Set K) (π' : IdealSheaf Λ K) (R' : Subalgebra Λ K) : Prop :=
  (∀ f ∈ R', ∃ s ∈ adjoinLaurentMonomials B₀ G R', ∃ t ∈ adjoinLaurentMonomials B₀ G R', IsUnitIn R' t ∧ f = s / t) ∧
  (∀ m ∈ boundaryMonoid π' R', ∃ u χ, IsUnitIn R' u ∧ χ ∈ laurentMonomials G ∧ m = u * χ)

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
