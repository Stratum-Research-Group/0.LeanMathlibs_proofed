import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LaurentMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace MonomialOfRadicalEqBoundary
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_singleton_subset_radical (R : Subalgebra vk.integer K) {b : K} (hb : b ∈ R) : span R {b} ⊆ radical R {b} := by
  intro y hy
  obtain ⟨r, hr, hy'⟩ := (SemistableChartLogCoordinates.mem_span_singleton R b y).1 hy
  refine ⟨?_, 1, ?_⟩
  · rw [hy']
    exact R.mul_mem hr hb
  · rw [pow_one]
    exact hy

theorem mem_monomials_principalIdeal_of_radical_subset (R : Subalgebra vk.integer K) {q b : K} (hq : q ∈ R) (hq0 : q ≠ 0) (hb : b ∈ R)
    (h : radical R {b} ⊆ radical R {q}) : q ∈ monomials (principalIdeal b) R := by
  refine ⟨hq, hq0, ?_⟩
  intro y hy
  exact h (span_singleton_subset_radical R hb hy)

end MonomialOfRadicalEqBoundary
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
