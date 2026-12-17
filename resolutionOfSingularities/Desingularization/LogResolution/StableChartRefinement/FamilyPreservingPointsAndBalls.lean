import Desingularization.LogResolution.StableChartRefinement.FamilyOfDynamics
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

def FamilySolvable : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtensionOfFamily Z t g →
  (∀ P, D.E0 P → ∃ s t₀, D.Gen (mapByFamily Z true t P) s ∧ D.Gen P t₀ ∧ X.Psi t P.1 s t₀ ∧
    ∀ P' ∈ D.disc P t₀, ∃ t', X.Psi t P'.1 s t' ∧ t₀ - t' ∈ D.tiny) ∧
  (∀ Q, D.E0 Q → ∃ s₀ t', D.Gen Q s₀ ∧ D.Gen (mapByFamily Z false t Q) t' ∧ X.Psi t (mapByFamily Z false t Q).1 s₀ t' ∧
    ∀ Q' ∈ D.disc Q s₀, ∃ s, X.Psi t (mapByFamily Z false t Q').1 s t' ∧ s₀ - s ∈ D.tiny)

def FamilyPreservesPointsAndBalls : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtensionOfFamily Z t g →
  (∀ Q, ChartDynamics.IsConjugateOverChartPoint Z Q → ChartDynamics.IsConjugateOverChartPoint Z (mapByFamily Z true t Q) ∧ ChartDynamics.IsConjugateOverChartPoint Z (mapByFamily Z false t Q)) ∧
  ∀ Q Q', ChartDynamics.IsConjugateOverChartPoint Z Q → ChartDynamics.SameChartBall Z Q Q' →
    ChartDynamics.SameChartBall Z (mapByFamily Z true t Q) (mapByFamily Z true t Q') ∧ ChartDynamics.SameChartBall Z (mapByFamily Z false t Q) (mapByFamily Z false t Q')

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
