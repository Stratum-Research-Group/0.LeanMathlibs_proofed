import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartDataAtZeroPotential
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem inValuationClosure_self {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (A : Set Ω) : ThickLocalUniformization.InValuationClosure w A A :=
  fun a ha ε hε => ⟨a, ha, by rw [sub_self, map_zero]; exact hε⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
