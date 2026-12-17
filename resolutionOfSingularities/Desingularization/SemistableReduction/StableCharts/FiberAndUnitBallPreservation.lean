import Desingularization.SemistableReduction.StableCharts.FamilySolvability
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def ExistsSecondChartPoint : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ S₂ : Subalgebra k Ω, (S₂ : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) →
  ∃ ρ : S₂ →ₐ[k] Ω, IsCentredPoint S₂ X.C₂.x ρ ∧
    (∀ (f : adjoinTuple K ![Y.u]) (f' : S₂), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → ρ f' = Y.Q f) ∧
    (∀ i (f' : S₂), (f' : Ω) = a i → ρ f' = a i) ∧ ∀ f, ρ f ∈ localHenselization (normValuation Ω) (productChartRing Z.R₁ a)

def FamilyPreservesFiber : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsCompatibleAutomorphism Z t g → ∀ Q, TowerExtensions.IsConjugateOfLaterIdentity Z Q → TowerExtensions.IsConjugateOfLaterIdentity Z (familyPoint Z true t Q) ∧ TowerExtensions.IsConjugateOfLaterIdentity Z (familyPoint Z false t Q)

def FamilyPreservesUnitBalls : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsCompatibleAutomorphism Z t g → ∀ Q Q', TowerExtensions.IsConjugateOfLaterIdentity Z Q → TowerExtensions.SameUnitBall Z Q Q' →
    TowerExtensions.SameUnitBall Z (familyPoint Z true t Q) (familyPoint Z true t Q') ∧ TowerExtensions.SameUnitBall Z (familyPoint Z false t Q) (familyPoint Z false t Q')

theorem familyPreservesFiberBalls_of_familyPreservesFiber (h1 : FamilyPreservesFiber (X := X) (Y := Y)) (h2 : FamilyPreservesUnitBalls (X := X) (Y := Y)) : FamilyPreservesFiberAndUnitBalls (X := X) (Y := Y) :=
  fun Z D J R₀ A₀ hH t ht g hG => ⟨h1 Z D J R₀ A₀ hH t ht g hG, h2 Z D J R₀ A₀ hH t ht g hG⟩

end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
