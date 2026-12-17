import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
noncomputable section
open IntermediateField
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BackwardStability
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics hiding ExistsStableToricRefinement
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def ExistsToricRefinementStable : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)), D.Lev = level Z → D.Θ = theta Z true →
  D.Θi = theta Z false → D.Close = AreClose Z → D.E0 = IsConjugateOfIdentity Z → D.E1 = IsConjugateOverGenericPoint Z → D.Gen = IsGenericParameter Z → D.b1 = SameUnitBall Z →
  (∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ) → (∀ s, s ∈ D.tiny ↔ ∀ i, ‖s i‖₊ * Y.ru < 1) →
  IsLargeExtension k Ω → CompleteSpace Ω → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k → IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1 →
  p.Prime → normValuation Ω (p : Ω) < 1 → ∀ (J : Set (Fin n)),
  (∀ t ∈ J, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
    (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
    IsStable Z.R₁ (Fin.append a Y.c) g) →
  (∀ g, IsNormPreservingTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g → IsStable Z.R₁ a g) →
  ∀ (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), DomainEqUnitBall Z D R₀ →
  R₀.HasMonomialDenominatorsOver A₀ → A₀ ≤ X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z)) →
  (∀ i, R₀.IsMonomial (X.C₂.x i)) → (X.C₂.R : Set Ω) ⊆ R₀.R →
  ∃ R₀' : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b), IsToricRefinement R₀ R₀' ∧ ∀ R₀'', (R₀'' = R₀' ∨ IsToricRefinement R₀' R₀'') →
    (∀ t ∈ J, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinParams K a, g f = (FF t).g f) → g Y.u = Y.u →
      (∀ i, g (Z.b i) = Z.b i) → IsStable R₀'' a g) ∧
    ∀ g, IsNormPreservingTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g → IsStable R₀'' a g

end
end BackwardStability
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
