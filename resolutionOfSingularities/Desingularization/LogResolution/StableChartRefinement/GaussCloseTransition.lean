import Desingularization.LogResolution.StableChartRefinement.LetterMoveAtBasePoint
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def TransitionAddGaussClose (Y : PushedValuation X) : Prop :=
  ∀ d : Fin X.e → Ω, IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val d 1 →
    ∀ ϑ : K →ₐ[k] Ω, (∀ b : centerSubring X.C₁, ϑ b = thetaPush X true (pushedPoint Y) Y.u Y.c b) →
    ∃ θ : ℝ, θ < 1 ∧ ∀ b : centerSubring X.C₁,
      ‖thetaPush X true ϑ Y.u d b - thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b‖ ≤ θ * ‖thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b‖

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
