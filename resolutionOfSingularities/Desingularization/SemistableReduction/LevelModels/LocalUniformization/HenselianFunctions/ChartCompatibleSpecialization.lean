import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointsExtensionDefs
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
namespace BallPointExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def IsChartCompatibleSpecialization (Z : LaterGaussExtension Y) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) : Prop :=
  ((X.ν₂ : K) : Ω) / Y.u ∈ localHenselization (normValuation Ω) C'.R ∧
  (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₂.R → ϑ f ∈ localHenselization (normValuation Ω) C'.R ∧ ‖ϑ f - f‖ < 1) ∧
  ∀ i (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = X.C₂.x i → ‖ϑ f‖ = ‖X.C₂.x i‖ ∧
    ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, ϑ f / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖ϑ f / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1

def AlmostAllSpecializationsChartCompatible : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω))
  (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)), DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun _ ϑ C' _ => IsChartCompatibleSpecialization Z ϑ C'

end BallPointExtension
end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
