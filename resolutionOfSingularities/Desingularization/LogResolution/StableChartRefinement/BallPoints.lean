import Desingularization.LogResolution.StableChartRefinement.DynamicsHypotheses
import Desingularization.LogResolution.StableChartRefinement.MonomialElements
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
namespace SecondChartExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def IsRestrictionSecondChart (X : ChartTower p K a FF ℓA) (P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) : Prop :=
  ∃ (h : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a) (π : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω), IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π ∧ π.comp (Subalgebra.inclusion h) = P₁

variable {X : ChartTower p K a FF ℓA}

theorem centerSubalgebraAdjoin_firstChart_le_secondChart (X : ChartTower p K a FF ℓA) : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  rintro f ⟨g, hg, h, hh, h1, rfl⟩
  exact ⟨g, sup_le_sup_right h12 _ hg, h, sup_le_sup_right h12 _ hh, h1, rfl⟩

def ExtendsToSecondChart (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (π : S →ₐ[k] Ω) (P₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) : Prop :=
  ∃ π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂ ∧ π₂.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)) = P₁ ∧
    ∀ (f : X.C₂.R) (z : S), (f : Ω) = z → π₂ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f) = π z

variable {Y : PushedValuationWithFamilies X}

def IsBallPoint (Z : GaussExtension Y) {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω) (Q : Point Z)
    (π : S →ₐ[k] Ω) : Prop :=
  IsInUnitBall (normValuation Ω) S C'.x π ∧ (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = π z) ∧
    (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖Q.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → Q.2 i = π z

def BallPointsExtend : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun _ _ C' S => ∀ Q π, IsBallPoint Z C' S Q π → ExtendsToSecondChart X S π Q.1 ∧ ∀ i, ‖Q.2 i‖ = ‖allGaussVars Z i‖

def ThetaBallPointsExtend : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun c _ C' S => ∀ Q π, IsBallPoint Z C' S Q π → ExtendsToSecondChart X S π Q.1 →
    (∀ i, ‖Q.2 i‖ = ‖allGaussVars Z i‖) → IsRestrictionSecondChart X (X.mΘ true (specializedParameter Z j c Q) Q.1)

end SecondChartExtension
end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
