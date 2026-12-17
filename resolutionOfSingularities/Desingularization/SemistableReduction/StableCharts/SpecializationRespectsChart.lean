import Desingularization.SemistableReduction.StableCharts.BallPointExtensionHypotheses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
namespace BallPointLevels
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def SpecializationRespectsChart (Z : LaterGaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (C' : MonomialChart (normValuation Ω) ϑ.fieldRange) : Prop :=
  ((X.ν₂ : K) : Ω) / Y.u ∈ localHenselization (normValuation Ω) C'.R ∧
  (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₂.R → ϑ f ∈ localHenselization (normValuation Ω) C'.R ∧ ‖ϑ f - f‖ < 1) ∧
  ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = X.C₂.x i → ‖ϑ f‖ = ‖X.C₂.x i‖ ∧
    ∃ e : Fin C'.r → ℤ, ϑ f / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧ ‖ϑ f / ∏ l, C'.x l ^ e l‖ = 1

def GenericSpecializationRespectsChart : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω))
  (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)), StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun _ ϑ C' _ => SpecializationRespectsChart Z ϑ C'

end BallPointLevels
end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
