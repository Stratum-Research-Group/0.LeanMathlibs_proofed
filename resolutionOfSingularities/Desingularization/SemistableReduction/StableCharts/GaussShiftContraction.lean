import Desingularization.SemistableReduction.StableCharts.LetterMoveBasePoint
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

def GaussShiftContraction (Y : PushedEmbedding X) : Prop :=
  ∀ d : Fin X.e → Ω, IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val d 1 →
    ∀ ϑ : K →ₐ[k] Ω, (∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c b) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ b : chartSubring X.C₁,
      ‖thetaPushOnChart X true ϑ Y.u d b - thetaPushOnChart X true (baseEmbedding Y) Y.u (Y.c + d) b‖ ≤ θ * ‖thetaPushOnChart X true (baseEmbedding Y) Y.u (Y.c + d) b‖

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
