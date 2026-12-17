import Desingularization.LogResolution.StableChartRefinement.TateExpansionOverFields
import Desingularization.LogResolution.StableChartRefinement.ApproximateRoots
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.DoubleCoeffBounds
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselClosureProperties
import Desingularization.LogResolution.ThickLocalUniformization.CharpolyRootsMonicEquation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TangentExpansion
universe u

namespace Desingularization.LogResolution.PushedBall

theorem presentedFunctionTateExpansion : PresentedFunctionTateExpansion.{u} := presentedFunctionTateExpansion_of_forall_field Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.RestrictedPowerSeriesExpansion.hasRestrictedPowerSeriesExpansion

open Filter Topology MvPolynomial in
theorem IsPresentedFunction.exists_tateExpansion (A : Type u) [CommRing A] {g : Subring A} (I : Ideal A) (F : Type u) [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] (e : ℕ) (f : (MvPolynomial (Fin e) A →+* F) → F) (b₀ : MvPolynomial (Fin e) A)
    (h : IsPresentedFunctionWithResidue (g.map C) (I.map C) f b₀) :
    ∃ c : (A →+* F) → (Fin e →₀ ℕ) → F, (∀ d, IsPresentedFunctionWithResidue g I (fun π => c π d) (b₀.coeff d)) ∧
      ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → (∀ d, ‖c π d‖ ≤ 1) ∧ Tendsto (c π) cofinite (𝓝 0) ∧
        ∀ σ : Fin e → F, (∀ i, ‖σ i‖ ≤ 1) → HasSum (fun d => c π d * ∏ i, σ i ^ d i) (f (eval₂Hom π σ)) :=
  presentedFunctionTateExpansion A g I F e f b₀ h

end Desingularization.LogResolution.PushedBall
