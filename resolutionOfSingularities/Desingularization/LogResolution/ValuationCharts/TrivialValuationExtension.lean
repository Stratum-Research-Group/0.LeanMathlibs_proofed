import Desingularization.LogResolution.ValuationCharts.TrivialValuationProductCharts
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem existsExtensionOfNearPoint_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ExistsExtensionOfNearPoint k Ω w := (fieldChartProperties_of_isTrivialOn hw).2.2.2.2.2.2.2.2

end Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
