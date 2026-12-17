import Desingularization.SemistableReduction.StableCharts.MappedCoefficientTables
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
namespace AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def GenericityOfSolutions : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsCompatibleAutomorphism Z t g → ∀ s τ : Fin X.e → Ω, (∀ l, evalAdditiveSystem p (X.ψ t l) id s τ = 0) →
    (TowerExtensions.IsGenericParameter Z (autPoint Z g (TowerExtensions.identityPoint Z)) s → TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) τ) ∧
    (TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) τ → TowerExtensions.IsGenericParameter Z (autPoint Z g (TowerExtensions.identityPoint Z)) s)

def PointsExtendNearAutomorphism : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ (S₂ : Subalgebra k Ω) (h : productChartRing X.C₁ a ≤ S₂), (S₂ : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) →
  ∀ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) → (∀ i, j (a i) = a i) → ∀ τ, TowerExtensions.IsGenericParameter Z (autPoint Z j (TowerExtensions.identityPoint Z)) τ →
  ∀ P' ∈ D.disc (autPoint Z j (TowerExtensions.identityPoint Z)) τ, ∃ π' : S₂ →ₐ[k] Ω, IsCentredPoint S₂ X.C₂.x π' ∧
    π'.comp (Subalgebra.inclusion h) = P'.1 ∧ ∀ f : S₂, ‖π' f - j f‖ < 1

end AdditiveSystems
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
