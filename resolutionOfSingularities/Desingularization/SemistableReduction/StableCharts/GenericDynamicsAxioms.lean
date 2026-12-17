import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.UnitBallDynamics
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def UnderPointInLevelSix (Z : LaterGaussExtension Y) : Prop :=
  ∀ π Q₀, IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π → Z.IsPointUnder π Q₀ → Q₀ ∈ X.Lev 6

def GenShiftLiesOverFirst (Z : LaterGaussExtension Y) : Prop := ∀ P s, IsConjugateOfIdentity Z P → IsGenericParameter Z P s → IsConjugateOfLaterIdentity Z (actParameter Z true s P)

def GenShiftPreservesOverFirst (Z : LaterGaussExtension Y) : Prop := ∀ Q c, IsConjugateOfLaterIdentity Z Q → IsGenericParameter Z Q c → IsConjugateOfLaterIdentity Z (actParameter Z true c Q)

def GenericThirdParameter (Z : LaterGaussExtension Y) : Prop := ∀ P s s', IsConjugateOfIdentity Z P → IsGenericParameter Z P s → IsGenericParameter Z P s' → ∃ t, IsGenericParameter Z P t ∧
  IsGenericParameter Z (actParameter Z true s P) (t - s) ∧ IsGenericParameter Z (actParameter Z true s' P) (t - s') ∧ IsGenericParameter Z (actParameter Z true t P) (s - t)

def GenericShiftMapsBallInto (Z : LaterGaussExtension Y) : Prop := ∀ Q c c' Q', IsConjugateOfLaterIdentity Z Q → IsGenericParameter Z Q c → (∀ i, ‖(c - c') i‖₊ * Y.ru < 1) →
  SameUnitBall Z Q Q' → SameUnitBall Z (actParameter Z true c Q) (actParameter Z true c' Q')

def GenericShiftMapsBallOnto (Z : LaterGaussExtension Y) : Prop := ∀ Q c c' Q'', IsConjugateOfLaterIdentity Z Q → IsGenericParameter Z Q c → (∀ i, ‖(c - c') i‖₊ * Y.ru < 1) →
  SameUnitBall Z (actParameter Z true c Q) Q'' → ∃ Q', SameUnitBall Z Q Q' ∧ actParameter Z true c' Q' = Q''

def HasGenericShiftDynamics : Prop := ∀ (Z : LaterGaussExtension Y), LargeField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.PerfectBaseField k → Z.HasBallLifting →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) →
  GenericThirdParameter Z ∧ GenericShiftMapsBallInto Z ∧ GenericShiftMapsBallOnto Z

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
