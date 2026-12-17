import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPointsOverEtaOne
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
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
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding FamilyPreservesPointsOverEtaOne FamilyPreservesGenericPoints FamilyMapsUnitBallsIntoUnitBalls ExistsHenselizationPointExtendingQ familyPreservesGenericPoints_of_pointsOverEtaOne
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def ExistsHenselizationPoint : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S₂ : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) →
  ∃ ρ : S₂ →ₐ[(Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))] Ω, IsCentredPoint S₂ X.C₂.x ρ ∧
    (∀ (f : adjoinParams K ![Y.u]) (f' : S₂), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → ρ f' = Y.Q f) ∧
    (∀ i (f' : S₂), (f' : Ω) = a i → ρ f' = a i) ∧ ∀ f, ρ f ∈ localHenselization (normValuation Ω) (productChartRing Z.R₁ a)

def FamilyPreservesFirstPoints : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtension Z t g → ∀ Q, BallDynamics.IsConjugateOverGenericPoint Z Q → BallDynamics.IsConjugateOverGenericPoint Z (familyPoint Z true t Q) ∧ BallDynamics.IsConjugateOverGenericPoint Z (familyPoint Z false t Q)

def FamilyPreservesUnitBalls : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtension Z t g → ∀ Q Q', BallDynamics.IsConjugateOverGenericPoint Z Q → BallDynamics.SameUnitBall Z Q Q' →
    BallDynamics.SameUnitBall Z (familyPoint Z true t Q) (familyPoint Z true t Q') ∧ BallDynamics.SameUnitBall Z (familyPoint Z false t Q) (familyPoint Z false t Q')

theorem familyPreservesFirstPointsAndBalls_of_firstPoints_unitBalls (h1 : FamilyPreservesFirstPoints (X := X) (Y := Y)) (h2 : FamilyPreservesUnitBalls (X := X) (Y := Y)) : FamilyPreservesFirstPointsAndBalls (X := X) (Y := Y) :=
  fun Z D J R₀ A₀ hH t ht g hG => ⟨h1 Z D J R₀ A₀ hH t ht g hG, h2 Z D J R₀ A₀ hH t ht g hG⟩

end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
