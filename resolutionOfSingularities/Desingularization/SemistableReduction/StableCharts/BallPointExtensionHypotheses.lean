import Desingularization.SemistableReduction.StableCharts.GenericSpecializationData
import Desingularization.SemistableReduction.StableCharts.MonomialUnits
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
namespace BallPointLevels
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def IsRestrictionOfPoint (X : ChartTowerData p K a FF ℓA) (P₁ : productChartRing X.C₁ a →ₐ[k] Ω) : Prop :=
  ∃ (h : productChartRing X.C₁ a ≤ productChartRing X.C₂ a) (π : productChartRing X.C₂ a →ₐ[k] Ω), IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π ∧ π.comp (Subalgebra.inclusion h) = P₁

variable {X : ChartTowerData p K a FF ℓA}

theorem firstChart_productChartRing_le_secondChart (X : ChartTowerData p K a FF ℓA) : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  rintro f ⟨g, hg, h, hh, h1, rfl⟩
  exact ⟨g, sup_le_sup_right h12 _ hg, h, sup_le_sup_right h12 _ hh, h1, rfl⟩

def IsRestrictionOfCompatiblePoint (X : ChartTowerData p K a FF ℓA) (S : Subalgebra k Ω) (π : S →ₐ[k] Ω) (P₁ : productChartRing X.C₁ a →ₐ[k] Ω) : Prop :=
  ∃ π₂ : productChartRing X.C₂ a →ₐ[k] Ω, IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂ ∧ π₂.comp (Subalgebra.inclusion (firstChart_productChartRing_le_secondChart X)) = P₁ ∧
    ∀ (f : X.C₂.R) (z : S), (f : Ω) = z → π₂ (Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing X.C₂ a) f) = π z

variable {Y : PushedValuation X}

def IsOnBall (Z : LaterGaussExtension Y) {L : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) (Q : Point Z)
    (π : S →ₐ[k] Ω) : Prop :=
  InUnitBall (normValuation Ω) S C'.x π ∧ (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = π z) ∧
    (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖Q.1 f - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = parameterAndGaussVariables Z i → Q.2 i = π z

def BallPointExtendsWithNorms : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun _ _ C' S => ∀ Q π, IsOnBall Z C' S Q π → IsRestrictionOfCompatiblePoint X S π Q.1 ∧ ∀ i, ‖Q.2 i‖ = ‖parameterAndGaussVariables Z i‖

def ThetaOfBallPointExtends : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun c _ C' S => ∀ Q π, IsOnBall Z C' S Q π → IsRestrictionOfCompatiblePoint X S π Q.1 →
    (∀ i, ‖Q.2 i‖ = ‖parameterAndGaussVariables Z i‖) → IsRestrictionOfPoint X (X.mΘ true (specializedParam Z j c Q) Q.1)

end BallPointLevels
end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
