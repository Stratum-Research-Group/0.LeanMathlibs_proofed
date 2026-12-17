import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPreservesGenericPoints
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding StabilityHypotheses
namespace DynamicalFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding StabilityHypotheses
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding FamilyPreservesGenericPoints FamilySolvesProperty
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def FamilySolvesPsiEquations : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtension Z t g →
  (∀ P, D.E0 P → ∃ s t₀, D.Gen (familyPoint Z true t P) s ∧ D.Gen P t₀ ∧ X.Psi t P.1 s t₀ ∧
    ∀ P' ∈ D.domain P t₀, ∃ t', X.Psi t P'.1 s t' ∧ t₀ - t' ∈ D.tiny) ∧
  (∀ Q, D.E0 Q → ∃ s₀ t', D.Gen Q s₀ ∧ D.Gen (familyPoint Z false t Q) t' ∧ X.Psi t (familyPoint Z false t Q).1 s₀ t' ∧
    ∀ Q' ∈ D.domain Q s₀, ∃ s, X.Psi t (familyPoint Z false t Q').1 s t' ∧ s₀ - s ∈ D.tiny)

def FamilyPreservesFirstPointsAndBalls : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtension Z t g →
  (∀ Q, BallDynamics.IsConjugateOverGenericPoint Z Q → BallDynamics.IsConjugateOverGenericPoint Z (familyPoint Z true t Q) ∧ BallDynamics.IsConjugateOverGenericPoint Z (familyPoint Z false t Q)) ∧
  ∀ Q Q', BallDynamics.IsConjugateOverGenericPoint Z Q → BallDynamics.SameUnitBall Z Q Q' →
    BallDynamics.SameUnitBall Z (familyPoint Z true t Q) (familyPoint Z true t Q') ∧ BallDynamics.SameUnitBall Z (familyPoint Z false t Q) (familyPoint Z false t Q')

end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
