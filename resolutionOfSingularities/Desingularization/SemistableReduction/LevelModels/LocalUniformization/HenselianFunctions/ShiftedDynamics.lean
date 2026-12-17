import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointsExtensionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def IsPointOver (Z : LaterGaussExtension Y) (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (P : ChartPoint Z) : Prop :=
  (∀ (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (f₀ : productChartRing X.C₁ a) (z : S), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ → (z : Ω) = ϑ f →
    P.1 f₀ = π z) ∧
  (∀ i (f₀ : productChartRing X.C₁ a), (f₀ : Ω) = a i → ‖P.1 f₀ - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allVars Z i → P.2 i = π z

def shiftedParameter (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) : Fin X.e → Ω := baseParam Y - specializedParam Z j c (identityPoint Z)

def ChartRingMapsIntoHenselization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun _ ϑ _ S => ∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S

def HenselianCommutesWithPoint : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun c ϑ C' S => (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ (Q : ChartPoint Z) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), IsInUnitBall (normValuation Ω) S C'.x π → (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = π z) →
      (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖Q.1 f - a i‖ < 1) → (∀ i (z : S), (z : Ω) = allVars Z i → Q.2 i = π z) →
      BallPointExtension.IsRestrictionOfPoint X Q.1 → IsPointOver Z ϑ S π (D.Θ (specializedParam Z j c Q) Q)

def InverseDynamicsMapsIntoBall : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun c ϑ C' S => (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), IsInUnitBall (normValuation Ω) S C'.x π → ∀ P : ChartPoint Z, IsPointOver Z ϑ S π P → BallPointExtension.IsRestrictionOfPoint X P.1 →
      D.Θi (specializedParam Z j c P) P ∈ ballPoints Z C' S

def ShiftedDynamicsMapsInto : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun c ϑ C' S => (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), IsInUnitBall (normValuation Ω) S C'.x π → ∀ P P₀ : ChartPoint Z, IsPointOver Z ϑ S π P → IsPointOver Z ϑ S S.val P₀ →
      BallPointExtension.IsRestrictionOfPoint X P.1 → BallPointExtension.IsRestrictionOfPoint X P₀.1 → (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) →
      D.b1 (D.Θ (shiftedParameter Z j c) P₀) (D.Θ (shiftedParameter Z j c) P)

def ShiftedDynamicsMapsOnto : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun c ϑ C' S => (∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ P₀ : ChartPoint Z, IsPointOver Z ϑ S S.val P₀ → BallPointExtension.IsRestrictionOfPoint X P₀.1 → (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) →
      ∀ Q'', D.b1 (D.Θ (shiftedParameter Z j c) P₀) Q'' → ∃ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧
        ∃ P : ChartPoint Z, IsPointOver Z ϑ S π P ∧ BallPointExtension.IsRestrictionOfPoint X P.1 ∧ D.Θ (shiftedParameter Z j c) P = Q''

end
end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
