import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemCoeffTables
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
namespace AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

def SolutionsPreserveGeneric : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtensionOfFamily Z t g → ∀ s τ : Fin X.e → Ω, (∀ l, additiveSystemValue p (X.ψ t l) id s τ = 0) →
    (ChartDynamics.IsGenericParam Z (mapByAut Z g (ChartDynamics.identityPoint Z)) s → ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) τ) ∧
    (ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) τ → ChartDynamics.IsGenericParam Z (mapByAut Z g (ChartDynamics.identityPoint Z)) s)

def PointsNearAutExtend : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ (S₂ : Subalgebra k Ω) (h : centerSubalgebraSupAdjoin X.C₁ a ≤ S₂), (S₂ : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) →
  ∀ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) → (∀ i, j (a i) = a i) → ∀ τ, ChartDynamics.IsGenericParam Z (mapByAut Z j (ChartDynamics.identityPoint Z)) τ →
  ∀ P' ∈ D.disc (mapByAut Z j (ChartDynamics.identityPoint Z)) τ, ∃ π' : S₂ →ₐ[k] Ω, IsCentredPoint S₂ X.C₂.x π' ∧
    π'.comp (Subalgebra.inclusion h) = P'.1 ∧ ∀ f : S₂, ‖π' f - j f‖ < 1

end AdditiveSystems
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
