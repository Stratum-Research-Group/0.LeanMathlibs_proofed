import Desingularization.LogResolution.ValuationCharts.TrivialValuationGauss
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem gaussExtGroundMonomializationFull_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : GaussExtGroundMonomializationFull k Ω w := by
  obtain ⟨p, hp, hc, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.gaussAdjoinPreserves p hk

theorem gaussExtLocalMonomialization_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : GaussExtLocalMonomialization k Ω w := fun κ K a hK hG hE =>
  ⟨(gaussExtGroundMonomializationFull_of_isTrivialOn hw κ K a hK hG).2.1 hE, (gaussExtGroundMonomializationFull_of_isTrivialOn hw κ K a hK hG).2.2.1⟩

theorem expNegEpsProperties_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ExpNegEpsProperties k Ω w := (fieldChartProperties_of_isTrivialOn hw).2.2.1

theorem uniformlyCloseOfLinked_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : UniformlyCloseOfLinked k Ω w := (fieldChartProperties_of_isTrivialOn hw).2.2.2.1

end Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
