import Desingularization.SemistableReduction.StableCharts.BallPointExtensionHypotheses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def IsPointOverComp (Z : LaterGaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω) (π : S →ₐ[k] Ω) (P : Point Z) : Prop :=
  (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : productChartRing X.C₁ a) (z : S), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ → (z : Ω) = ϑ f →
    P.1 f₀ = π z) ∧
  (∀ i (f₀ : productChartRing X.C₁ a), (f₀ : Ω) = a i → ‖P.1 f₀ - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = parameterAndGaussVariables Z i → P.2 i = π z

def shiftedParam (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) : Fin X.e → Ω := baseParam Y - specializedParam Z j c (identityPoint Z)

def ThetaMapsIntoHenselization : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun _ ϑ _ S => ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S

def ThetaCommutesWithPoint : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun c ϑ C' S => (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ (Q : Point Z) (π : S →ₐ[k] Ω), InUnitBall (normValuation Ω) S C'.x π → (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = π z) →
      (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → ‖Q.1 f - a i‖ < 1) → (∀ i (z : S), (z : Ω) = parameterAndGaussVariables Z i → Q.2 i = π z) →
      BallPointLevels.IsRestrictionOfPoint X Q.1 → IsPointOverComp Z ϑ S π (D.Θ (specializedParam Z j c Q) Q)

def ThetaInvMapsToBall : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun c ϑ C' S => (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ (π : S →ₐ[k] Ω), InUnitBall (normValuation Ω) S C'.x π → ∀ P : Point Z, IsPointOverComp Z ϑ S π P → BallPointLevels.IsRestrictionOfPoint X P.1 →
      D.Θi (specializedParam Z j c P) P ∈ ballPoints Z C' S

def ThetaMapsIntoGaussBall : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun c ϑ C' S => (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ (π : S →ₐ[k] Ω), InUnitBall (normValuation Ω) S C'.x π → ∀ P P₀ : Point Z, IsPointOverComp Z ϑ S π P → IsPointOverComp Z ϑ S S.val P₀ →
      BallPointLevels.IsRestrictionOfPoint X P.1 → BallPointLevels.IsRestrictionOfPoint X P₀.1 → (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) →
      D.b1 (D.Θ (shiftedParam Z j c) P₀) (D.Θ (shiftedParam Z j c) P)

def ThetaMapsOntoGaussBall : Prop := ∀ (Z : LaterGaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  StandingHypotheses Z D H₀ → IsTrueForGenericSpecialization Z j H₀ fun c ϑ C' S => (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ P₀ : Point Z, IsPointOverComp Z ϑ S S.val P₀ → BallPointLevels.IsRestrictionOfPoint X P₀.1 → (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) →
      ∀ Q'', D.b1 (D.Θ (shiftedParam Z j c) P₀) Q'' → ∃ π : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S C'.x π ∧
        ∃ P : Point Z, IsPointOverComp Z ϑ S π P ∧ BallPointLevels.IsRestrictionOfPoint X P.1 ∧ D.Θ (shiftedParam Z j c) P = Q''

end
end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
