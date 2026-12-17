import Desingularization.LogResolution.ValuationCharts.TrivialValuationCharts
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem chartIsIntegrallyClosed_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ChartIsIntegrallyClosed k Ω w := by
  obtain ⟨p, hp, hc, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.chartIntegrallyClosed_of_charP p hk

theorem dualDerivationsExistUnique_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : DualDerivationsExistUnique k Ω w := by
  obtain ⟨p, hp, hc, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.existsUniqueDualDerivations_of_charP p hk

end Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
