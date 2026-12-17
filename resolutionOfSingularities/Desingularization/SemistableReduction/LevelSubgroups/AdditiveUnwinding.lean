import Desingularization.SemistableReduction.LevelSubgroups.FiniteSubgroupInvariantFactor
import Desingularization.SemistableReduction.LevelSubgroups.PrimePowerAdditiveRewrite
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames

theorem additiveUnwinding {p : ℕ} : Desingularization.SemistableReduction.AlgClosedValuedFields.AdditiveUnwinding.{u} p := by
  intro E _ _ _ N G hG
  exact AdditiveSeries.exists_finite_subgroup_invariant_polynomials_factor p G hG

theorem additiveUnwindingPowerSeries {p : ℕ} : Desingularization.SemistableReduction.AlgClosedValuedFields.AdditiveUnwindingPowerSeries.{u} p := by
  intro E _ _ _ N ψ hψ hψ0
  exact AdditiveSeries.exists_additivePolyEval_rewrite_of_support_prime_pow p ψ hψ hψ0

end Desingularization.SemistableReduction.AnalyticFrames
