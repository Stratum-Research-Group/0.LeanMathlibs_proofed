import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.NormValuationCompleteness
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κg : Subfield Ω}

theorem isCompleteValuation_normValuation [CompleteSpace Ω] : Desingularization.LogResolution.LocalMonomialization.IsCompleteValuation (normValuation Ω) := by
  intro a ha
  have hc : CauchySeq a := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := ha ⟨ε, hε.le⟩ hε
    exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; exact_mod_cast hN m hm n hn⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl ε (by exact_mod_cast hε)
  exact ⟨N, fun n hn => by have := hN n hn; rw [dist_eq_norm] at this; exact_mod_cast this⟩

variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem norm_le_one_and_exists_close_of_mem_localHenselization {B : Subalgebra k Ω} (hB : ∀ f ∈ B, ‖f‖ ≤ 1) {f : Ω} (hf : f ∈ localHenselization κg (normValuation Ω) B) :
    ‖f‖ ≤ 1 ∧ ∃ f₁ ∈ centerLocalization (normValuation Ω) B, ‖f - f₁‖ < 1 := by
  rw [LocalHenselization.localHenselization_eq_henselValues] at hf
  obtain ⟨h1, a, ha, h2⟩ := henselValues.norm_le_one_and_exists_close_of_mem (fun x hx => by
    obtain ⟨a, ha, b, hb, h1, rfl⟩ := (henselValues.mem_centerSubring_iff _ _ _).1 hx
    rw [norm_div, show ‖b‖ = 1 from congrArg NNReal.toReal h1, div_one]; exact hB a ha) hf
  exact ⟨h1, a, (henselValues.mem_centerSubring_iff _ _ _).1 ha, h2⟩

end Desingularization.LogResolution.PushedBall.NormValuationCompleteness
