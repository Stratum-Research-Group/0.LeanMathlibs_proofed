import Desingularization.LogResolution.StableChartRefinement.BallPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
namespace SecondChartExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def SpecializationProperties (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) : Prop :=
  ((X.ν₂ : K) : Ω) / Y.u ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧
  (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₂.R → ϑ f ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧ ‖ϑ f - f‖ < 1) ∧
  ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = X.C₂.x i → ‖ϑ f‖ = ‖X.C₂.x i‖ ∧
    ∃ e : Fin C'.r → ℤ, ϑ f / ∏ l, C'.x l ^ e l ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧ ‖ϑ f / ∏ l, C'.x l ^ e l‖ = 1

def EventuallySpecializationProperties : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω))
  (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)), DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun _ ϑ C' _ => SpecializationProperties Z ϑ C'

end SecondChartExtension
end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
