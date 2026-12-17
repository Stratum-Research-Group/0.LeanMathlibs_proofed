import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts
namespace DenseValueGroup
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem isTrivialOn_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : Henselization.IsTrivialOn k Ω (normValuation Ω) := by
  intro c hc
  rw [normValuation_apply]
  ext
  simpa using hB.triv c hc

theorem numParamCoords_pos [Desingularization.LogResolution.IsPerfectPrimeField k] {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κg) (hP : CorankPos κg K) : 0 < C.c := by
  obtain ⟨p, _, _, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  rw [← LargeHahnField.corank_eq_numParamCoords p hk C hC]
  exact hP

end DenseValueGroup

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

open Desingularization.LogResolution.PushedBall.DenseValueGroup in
theorem valueGroupDense : ValueGroupDense k Ω := by
  intro κ _ _ _ _ K hV hE hF hP
  obtain ⟨p, _, _, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨A, hA⟩ := hV.1.1
  obtain ⟨C, hG, -⟩ := hE A hA ∅ (by simp)
  exact Desingularization.LogResolution.FormalFlows.denseValueGroupOfParamCoords_of_perfectBaseField p hk κ K C hG (numParamCoords_pos C hG hP).ne' hE hF

end Desingularization.LogResolution.PushedBall
