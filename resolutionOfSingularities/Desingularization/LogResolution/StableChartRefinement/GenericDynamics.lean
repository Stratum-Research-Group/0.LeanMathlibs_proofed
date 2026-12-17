import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def UnderPointMemLevelSix (Z : GaussExtension Y) : Prop :=
  ∀ π Q₀, IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π → Z.LiesUnder π Q₀ → Q₀ ∈ X.Lev 6

def IsOverOfGenericConjugate (Z : GaussExtension Y) : Prop := ∀ P s, IsConjugateOfIdentity Z P → IsGenericParam Z P s → IsConjugateOverChartPoint Z (thetaMap Z true s P)

def IsOverOfGenericIsOver (Z : GaussExtension Y) : Prop := ∀ Q c, IsConjugateOverChartPoint Z Q → IsGenericParam Z Q c → IsConjugateOverChartPoint Z (thetaMap Z true c Q)

def ExistsCommonGenericTranslate (Z : GaussExtension Y) : Prop := ∀ P s s', IsConjugateOfIdentity Z P → IsGenericParam Z P s → IsGenericParam Z P s' → ∃ t, IsGenericParam Z P t ∧
  IsGenericParam Z (thetaMap Z true s P) (t - s) ∧ IsGenericParam Z (thetaMap Z true s' P) (t - s') ∧ IsGenericParam Z (thetaMap Z true t P) (s - t)

def GaussStableMapsInto (Z : GaussExtension Y) : Prop := ∀ Q c c' Q', IsConjugateOverChartPoint Z Q → IsGenericParam Z Q c → (∀ i, ‖(c - c') i‖₊ * Y.ru < 1) →
  SameChartBall Z Q Q' → SameChartBall Z (thetaMap Z true c Q) (thetaMap Z true c' Q')

def GaussStableMapsOnto (Z : GaussExtension Y) : Prop := ∀ Q c c' Q'', IsConjugateOverChartPoint Z Q → IsGenericParam Z Q c → (∀ i, ‖(c - c') i‖₊ * Y.ru < 1) →
  SameChartBall Z (thetaMap Z true c Q) Q'' → ∃ Q', SameChartBall Z Q Q' ∧ thetaMap Z true c' Q' = Q''

def GenericDynamicsOfHyps : Prop := ∀ (Z : GaussExtension Y), IsLargeHahnField k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → Z.LiftsCloseMoves →
  IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 → IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 →
  (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
    (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) →
  ExistsCommonGenericTranslate Z ∧ GaussStableMapsInto Z ∧ GaussStableMapsOnto Z

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
