import Desingularization.SemistableReduction.StableCharts.FamilyExistenceConditions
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

def FamilySolves : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsCompatibleAutomorphism Z t g →
  (∀ P, D.E0 P → ∃ s t₀, D.Gen (familyPoint Z true t P) s ∧ D.Gen P t₀ ∧ X.Psi t P.1 s t₀ ∧
    ∀ P' ∈ D.disc P t₀, ∃ t', X.Psi t P'.1 s t' ∧ t₀ - t' ∈ D.tiny) ∧
  (∀ Q, D.E0 Q → ∃ s₀ t', D.Gen Q s₀ ∧ D.Gen (familyPoint Z false t Q) t' ∧ X.Psi t (familyPoint Z false t Q).1 s₀ t' ∧
    ∀ Q' ∈ D.disc Q s₀, ∃ s, X.Psi t (familyPoint Z false t Q').1 s t' ∧ s₀ - s ∈ D.tiny)

def FamilyPreservesFiberAndUnitBalls : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsCompatibleAutomorphism Z t g →
  (∀ Q, TowerExtensions.IsConjugateOfLaterIdentity Z Q → TowerExtensions.IsConjugateOfLaterIdentity Z (familyPoint Z true t Q) ∧ TowerExtensions.IsConjugateOfLaterIdentity Z (familyPoint Z false t Q)) ∧
  ∀ Q Q', TowerExtensions.IsConjugateOfLaterIdentity Z Q → TowerExtensions.SameUnitBall Z Q Q' →
    TowerExtensions.SameUnitBall Z (familyPoint Z true t Q) (familyPoint Z true t Q') ∧ TowerExtensions.SameUnitBall Z (familyPoint Z false t Q) (familyPoint Z false t Q')

end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
