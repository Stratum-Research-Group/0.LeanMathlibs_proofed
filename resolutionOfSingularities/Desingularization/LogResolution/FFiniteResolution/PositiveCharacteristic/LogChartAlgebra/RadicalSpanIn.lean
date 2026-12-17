import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartLocalization
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.GradedCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

universe u

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_spanIn (R : Subalgebra k K) (X : Set K) : spanIn R (spanIn R X) = spanIn R X := by
  simp only [spanIn, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem radicalIn_spanIn (R : Subalgebra k K) (X : Set K) : radicalIn R (spanIn R X) = radicalIn R X := by
  simp only [radicalIn, spanIn_spanIn]

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.GradedCharts
