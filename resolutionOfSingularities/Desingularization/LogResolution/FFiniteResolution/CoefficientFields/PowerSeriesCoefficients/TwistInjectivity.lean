import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldTwistInjectivity
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

theorem trdegLeOfFold (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.TrdegLeOfFold.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hf
  exact trdeg_foldBaseField_le σ j a rc hH

theorem twistInjective (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.TwistInjective.{u} p :=
  Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.twistInjective_of_trdegLeOfFold p (trdegLeOfFold p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions
