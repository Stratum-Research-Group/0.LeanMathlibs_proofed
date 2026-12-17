import Desingularization.LogResolution.StableChartRefinement.FamilyPreservingPointsAndBalls
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

def ExistsPointOfHenselization : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S₂ : Subalgebra k Ω, (S₂ : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) →
  ∃ ρ : S₂ →ₐ[k] Ω, IsCentredPoint S₂ X.C₂.x ρ ∧
    (∀ (f : adjoinTuple K ![Y.u]) (f' : S₂), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → ρ f' = Y.Q f) ∧
    (∀ i (f' : S₂), (f' : Ω) = a i → ρ f' = a i) ∧ ∀ f, ρ f ∈ localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ a)

def FamilyPreservesGenericPoints : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtensionOfFamily Z t g → ∀ Q, ChartDynamics.IsConjugateOverChartPoint Z Q → ChartDynamics.IsConjugateOverChartPoint Z (mapByFamily Z true t Q) ∧ ChartDynamics.IsConjugateOverChartPoint Z (mapByFamily Z false t Q)

def FamilyMapsUnitBalls : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtensionOfFamily Z t g → ∀ Q Q', ChartDynamics.IsConjugateOverChartPoint Z Q → ChartDynamics.SameChartBall Z Q Q' →
    ChartDynamics.SameChartBall Z (mapByFamily Z true t Q) (mapByFamily Z true t Q') ∧ ChartDynamics.SameChartBall Z (mapByFamily Z false t Q) (mapByFamily Z false t Q')

theorem familyPreservesPointsAndBalls_of_familyMapsUnitBalls (h1 : FamilyPreservesGenericPoints (X := X) (Y := Y)) (h2 : FamilyMapsUnitBalls (X := X) (Y := Y)) : FamilyPreservesPointsAndBalls (X := X) (Y := Y) :=
  fun Z D J R₀ A₀ hH t ht g hG => ⟨h1 Z D J R₀ A₀ hH t ht g hG, h2 Z D J R₀ A₀ hH t ht g hG⟩

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
