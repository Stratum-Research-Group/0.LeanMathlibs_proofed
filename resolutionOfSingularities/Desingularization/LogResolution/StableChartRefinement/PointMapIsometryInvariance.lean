import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.StableChartRefinement.ChartTower
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace ChartDynamics
namespace GaussStableDynamics

theorem apply_comp_isometry_of_isPresentedFunctionWithResidue {A : Type u} [CommRing A] {gA : Subring A} {F : Type u} [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [IsAlgClosed F] {I : Ideal A} {f : (A →+* F) → F} {a₀ : A} (hf : IsPresentedFunctionWithResidue gA I f a₀)
    (ι : F →+* F) (hι : ∀ z, ‖ι z‖ = ‖z‖) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) :
    f (ι.comp π) = ι (f π) :=
  IsPresentedFunction.comp_isometry hf ι hι π hπ

theorem comp_evalPoint {R : Type u} [CommRing R] {F : Type u} [NormedField F] {e : ℕ} (ι : F →+* F) (Q : R →+* F)
    (s : Fin e → F) : ι.comp (Desingularization.HenselianFunctions.evalPoint Q s) = Desingularization.HenselianFunctions.evalPoint (ι.comp Q) (ι ∘ s) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [Desingularization.HenselianFunctions.evalPoint]
  · intro i
    simp [Desingularization.HenselianFunctions.evalPoint]

section
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem secondPointMap_comp_isometry [CompleteSpace Ω] [IsAlgClosed Ω] (X : ChartTower p K a FF ℓA) (bb : Bool) (ι : Ω →+* Ω)
    (hι : ∀ z, ‖ι z‖ = ‖z‖) (π : MvPolynomial (Fin X.e) (centerSubring X.C₂) →+* Ω)
    (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e) π) (b : centerSubring X.C₁) :
    X.T₂ bb (ι.comp π) b = ι (X.T₂ bb π b) := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  let b' : centerSubring X.C₂ := ⟨b.1, h12 b.2⟩
  exact apply_comp_isometry_of_isPresentedFunctionWithResidue ((X.h₂ bb).hf b b' rfl) ι hι π hπ

end

end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
