import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution

def ProjOfFiniteTypeIsProjective : Prop :=
  ∀ {R A : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜], Algebra.FiniteType R A → Module.Finite R (𝒜 0) →
      IsProjectiveOver (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0))))

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution
