import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def PointUnderLiesInLevelSix (Z : LaterGaussExtension Y) : Prop :=
  ∀ π Q₀, IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π → Z.LiesUnder π Q₀ → Q₀ ∈ X.Lev 6

def GenericPushLiesOverEtaOne (Z : LaterGaussExtension Y) : Prop := ∀ P s, IsConjugateOfIdentity Z P → IsGenericParameter Z P s → IsConjugateOverGenericPoint Z (theta Z true s P)

def GenericPushPreservesOverEtaOne (Z : LaterGaussExtension Y) : Prop := ∀ Q c, IsConjugateOverGenericPoint Z Q → IsGenericParameter Z Q c → IsConjugateOverGenericPoint Z (theta Z true c Q)

def ExistsCommonGenericParam (Z : LaterGaussExtension Y) : Prop := ∀ P s s', IsConjugateOfIdentity Z P → IsGenericParameter Z P s → IsGenericParameter Z P s' → ∃ t, IsGenericParameter Z P t ∧
  IsGenericParameter Z (theta Z true s P) (t - s) ∧ IsGenericParameter Z (theta Z true s' P) (t - s') ∧ IsGenericParameter Z (theta Z true t P) (s - t)

def PushMapsUnitBallInto (Z : LaterGaussExtension Y) : Prop := ∀ Q c c' Q', IsConjugateOverGenericPoint Z Q → IsGenericParameter Z Q c → (∀ i, ‖(c - c') i‖₊ * Y.ru < 1) →
  SameUnitBall Z Q Q' → SameUnitBall Z (theta Z true c Q) (theta Z true c' Q')

def PushMapsUnitBallOnto (Z : LaterGaussExtension Y) : Prop := ∀ Q c c' Q'', IsConjugateOverGenericPoint Z Q → IsGenericParameter Z Q c → (∀ i, ‖(c - c') i‖₊ * Y.ru < 1) →
  SameUnitBall Z (theta Z true c Q) Q'' → ∃ Q', SameUnitBall Z Q Q' ∧ theta Z true c' Q' = Q''

def GenericPushPropertiesOfHyps : Prop := ∀ (Z : LaterGaussExtension Y), IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k → Z.HasBallProperty →
  IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStable Z.R₁ (Fin.append a Y.c) g) →
  ExistsCommonGenericParam Z ∧ PushMapsUnitBallInto Z ∧ PushMapsUnitBallOnto Z

end
end GenericPush
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
