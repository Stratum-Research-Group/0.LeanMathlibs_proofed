import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LetterMoveBasePoint
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def ThetaAdditiveNear (Y : PushedEmbedding X) : Prop :=
  ∀ d : Fin X.e → Ω, IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val d 1 →
    ∀ ϑ : K →ₐ[k] Ω, (∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (restrictedPoint Y) Y.u Y.c b) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ b : chartSubring X.C₁,
      ‖thetaPushOnChart X true ϑ Y.u d b - thetaPushOnChart X true (restrictedPoint Y) Y.u (Y.c + d) b‖ ≤ θ * ‖thetaPushOnChart X true (restrictedPoint Y) Y.u (Y.c + d) b‖

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
