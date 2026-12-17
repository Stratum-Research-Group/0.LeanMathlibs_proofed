import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallDynamicsHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialElements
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
namespace BallPointExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

def IsRestrictionOfPoint (X : ChartTower p K a FF ℓA) (P₁ : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Prop :=
  ∃ (h : productChartRing X.C₁ a ≤ productChartRing X.C₂ a) (π : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π ∧ π.comp (Subalgebra.inclusion h) = P₁

variable {X : ChartTower p K a FF ℓA}

theorem productChartRing_firstChart_le_secondChart (X : ChartTower p K a FF ℓA) : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  rintro f ⟨g, hg, h, hh, h1, rfl⟩
  exact ⟨g, sup_le_sup_right h12 _ hg, h, sup_le_sup_right h12 _ hh, h1, rfl⟩

def ExtendsToPointAgreeing (X : ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (P₁ : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Prop :=
  ∃ π₂ : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂ ∧ π₂.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) = P₁ ∧
    ∀ (f : X.C₂.R) (z : S), (f : Ω) = z → π₂ (Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) f) = π z

variable {Y : PushedValuationData X}

def IsOnBall (Z : LaterGaussExtension Y) {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (Q : ChartPoint Z)
    (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Prop :=
  IsInUnitBall (normValuation Ω) S C'.x π ∧ (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = π z) ∧
    (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖Q.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allVars Z i → Q.2 i = π z

def BallPointsExtendAndPreserveNorms : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun _ _ C' S => ∀ Q π, IsOnBall Z C' S Q π → ExtendsToPointAgreeing X S π Q.1 ∧ ∀ i, ‖Q.2 i‖ = ‖allVars Z i‖

def BallPointsActionExtends : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyForSpecializations Z j H₀ fun c _ C' S => ∀ Q π, IsOnBall Z C' S Q π → ExtendsToPointAgreeing X S π Q.1 →
    (∀ i, ‖Q.2 i‖ = ‖allVars Z i‖) → IsRestrictionOfPoint X (X.mΘ true (specializedParam Z j c Q) Q.1)

end BallPointExtension
end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
