import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u
variable (k : Type u) [Field k]
structure LocalMonomialOrders : Prop where
  div : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ord (Desingularization.LogRegularModels.pullback X π₀) ξ m ≤ ord (Desingularization.LogRegularModels.pullback X π₀) ξ m')
  gen : ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' m ∧ ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, (R' ≤ ξ ↔ ord (Desingularization.LogRegularModels.pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R', ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn R' (m' / m)
theorem LocalToricStructure.toLocalMonomialOrders {k : Type u} [Field k] (h : LocalToricStructure k) : LocalMonomialOrders k := ⟨h.div, h.gen⟩
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
