import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdditiveSystemCoeffTables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
namespace AdditiveSystemSolutions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def GenericSolutionsCorrespond : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtension Z t g → ∀ s τ : Fin X.e → Ω, (∀ l, additiveSystemValue p (X.ψ t l) id s τ = 0) →
    (BallDynamics.IsGenericParameter Z (mapPointByAut Z g (BallDynamics.identityPoint Z)) s → BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) τ) ∧
    (BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) τ → BallDynamics.IsGenericParameter Z (mapPointByAut Z g (BallDynamics.identityPoint Z)) s)

def PointsNearConjugateExtend : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ (S₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : productChartRing X.C₁ a ≤ S₂), (S₂ : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) →
  ∀ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) → (∀ i, j (a i) = a i) → ∀ τ, BallDynamics.IsGenericParameter Z (mapPointByAut Z j (BallDynamics.identityPoint Z)) τ →
  ∀ P' ∈ D.domain (mapPointByAut Z j (BallDynamics.identityPoint Z)) τ, ∃ π' : S₂ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint S₂ X.C₂.x π' ∧
    π'.comp (Subalgebra.inclusion h) = P'.1 ∧ ∀ f : S₂, ‖π' f - j f‖ < 1

end AdditiveSystemSolutions
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
