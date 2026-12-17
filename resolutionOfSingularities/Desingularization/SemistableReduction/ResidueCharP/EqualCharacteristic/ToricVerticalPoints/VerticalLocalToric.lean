import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def IsVertical (R : Subalgebra vk.integer K) : Prop := ∃ a : k, a ≠ 0 ∧ vk a < 1 ∧ algebraMap k K a ∈ nonunitsIn R

def IsGoodAtVerticalPoints (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K) : Prop :=
  IsSeparatedVariety X ∧ IsCoherentIdealSheaf X π₀ ∧ IsSeparatedVariety V ∧ IsOver V X ∧ (∀ R ∈ V, IsVertical R → HasLogCoordinates (pullback X π₀) R) ∧
    ∃ c : k, c ≠ 0 ∧ vk c < 1 ∧ ∀ R ∈ V, radical R (pullback X π₀ R) = radical R {algebraMap k K c}
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure PullbackMonomialsLocallyToric : Prop where
  ordF : ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (ξ : Subalgebra vk.integer K), IsPoint ξ → IsBoundaryComponent π ξ →
    (∀ m ∈ monomials π ξ, ∀ m' ∈ monomials π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ IsUnitIn ξ m)) ∧
    ∀ u, IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x
  fin : ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, (componentsThrough V (pullback X π₀) R).Finite
  div : ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∀ m' ∈ monomials (pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ componentsThrough V (pullback X π₀) R, ord (pullback X π₀) ξ m ≤ ord (pullback X π₀) ξ m')
  gen : ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' m ∧ ∀ ξ ∈ componentsThrough V (pullback X π₀) R, (R' ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ monomials (pullback X π₀) R', ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m)
  face : ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, (∃ ξ ∈ componentsThrough V (pullback X π₀) R, ord (pullback X π₀) ξ m = 0) →
      ∃ η ∈ V, R ≤ η ∧ IsStratum (pullback X π₀) η ∧ IsUnitIn η m ∧
        ∀ ξ ∈ componentsThrough V (pullback X π₀) R, (η ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)
  uniq : ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratum (pullback X π₀) η → IsStratum (pullback X π₀) η' →
      componentsThrough V (pullback X π₀) η = componentsThrough V (pullback X π₀) η' → η = η'
  strata : ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.strata V (pullback X π₀)).Finite

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
