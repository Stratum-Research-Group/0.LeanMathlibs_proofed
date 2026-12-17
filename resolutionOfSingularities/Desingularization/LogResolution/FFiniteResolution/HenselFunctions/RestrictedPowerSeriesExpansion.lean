import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

def HasRestrictedPowerSeriesExpansion (κ : Type u) [Field κ] : Prop := ∀ (A : Type u) [CommRing A] [Algebra κ A] (I : Ideal A) (F : Type u)
  [NormedField F] [IsUltrametricDist F] [CompleteSpace F] (e : ℕ) (f : (MvPolynomial (Fin e) A →+* F) → F)
  (b₀ : MvPolynomial (Fin e) A), IsPresentedFunctionWithResidue κ (I.map MvPolynomial.C) f b₀ →
  ∃ c : (A →+* F) → (Fin e →₀ ℕ) → F, (∀ d, IsPresentedFunctionWithResidue κ I (fun π => c π d) (b₀.coeff d)) ∧
    ∀ π, IsAdmissible I π → (∀ d, ‖c π d‖ ≤ 1) ∧ Tendsto (c π) cofinite (𝓝 0) ∧
      ∀ σ : Fin e → F, (∀ i, ‖σ i‖ ≤ 1) → HasSum (fun d => c π d * ∏ i, σ i ^ d i) (f (eval₂Hom π σ))

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions
