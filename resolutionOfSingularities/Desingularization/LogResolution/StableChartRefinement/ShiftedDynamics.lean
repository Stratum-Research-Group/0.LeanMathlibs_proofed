import Desingularization.LogResolution.StableChartRefinement.BallPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def IsLiftedPoint (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω) (π : S →ₐ[k] Ω) (P : Point Z) : Prop :=
  (∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f₀ : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ → (z : Ω) = ϑ f →
    P.1 f₀ = π z) ∧
  (∀ i (f₀ : centerSubalgebraSupAdjoin X.C₁ a), (f₀ : Ω) = a i → ‖P.1 f₀ - a i‖ < 1) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = π z

def shiftedParameter (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) : Fin X.e → Ω := baseParameter Y - specializedParameter Z j c (identityPoint Z)

def HenselianFunctionsMapIntoSubalgebra : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun _ ϑ _ S => ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S

def HenselianCommutesWithPoint : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun c ϑ C' S => (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ (Q : Point Z) (π : S →ₐ[k] Ω), IsInUnitBall (normValuation Ω) S C'.x π → (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = π z) →
      (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → ‖Q.1 f - a i‖ < 1) → (∀ i (z : S), (z : Ω) = allGaussVars Z i → Q.2 i = π z) →
      SecondChartExtension.IsRestrictionSecondChart X Q.1 → IsLiftedPoint Z ϑ S π (D.Θ (specializedParameter Z j c Q) Q)

def InverseDynamicsMapsIntoBall : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun c ϑ C' S => (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ (π : S →ₐ[k] Ω), IsInUnitBall (normValuation Ω) S C'.x π → ∀ P : Point Z, IsLiftedPoint Z ϑ S π P → SecondChartExtension.IsRestrictionSecondChart X P.1 →
      D.Θi (specializedParameter Z j c P) P ∈ ballPoints Z C' S

def ShiftedDynamicsMapsInto : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun c ϑ C' S => (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ (π : S →ₐ[k] Ω), IsInUnitBall (normValuation Ω) S C'.x π → ∀ P P₀ : Point Z, IsLiftedPoint Z ϑ S π P → IsLiftedPoint Z ϑ S S.val P₀ →
      SecondChartExtension.IsRestrictionSecondChart X P.1 → SecondChartExtension.IsRestrictionSecondChart X P₀.1 → (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) →
      D.b1 (D.Θ (shiftedParameter Z j c) P₀) (D.Θ (shiftedParameter Z j c) P)

def ShiftedDynamicsSurjects : Prop := ∀ (Z : GaussExtension Y) (j : Fin Z.m), Z.r j = Y.ru → ∀ (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
  DynamicsHypotheses Z D H₀ → EventuallyAtGoodSpecializations Z j H₀ fun c ϑ C' S => (∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) →
    ∀ P₀ : Point Z, IsLiftedPoint Z ϑ S S.val P₀ → SecondChartExtension.IsRestrictionSecondChart X P₀.1 → (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) →
      ∀ Q'', D.b1 (D.Θ (shiftedParameter Z j c) P₀) Q'' → ∃ π : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S C'.x π ∧
        ∃ P : Point Z, IsLiftedPoint Z ϑ S π P ∧ SecondChartExtension.IsRestrictionSecondChart X P.1 ∧ D.Θ (shiftedParameter Z j c) P = Q''

end
end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
