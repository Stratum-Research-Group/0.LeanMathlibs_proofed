import Desingularization.SemistableReduction.StableCharts.ExtendToAdjoinFormalFlow
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization

theorem formalFlowExtendsToGauss (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    FormalFlowExtendsToGauss k Ω := by
  intro _ _ _ _ L A m b r hr hG
  have hr0 : ∀ i, 0 < r i := fun i => (hr i).1
  have hr1 : ∀ i, r i ≤ 1 := fun i => (hr i).2
  refine ⟨LawPowerSeries.extendToAdjoin A hr0 hG hr1, ⟨rfl, fun f e => LawPowerSeries.powerSeriesCoeff_seriesExtensionAlgHom_baseInclusion A hr0 hG e f, fun f hf => ?_⟩,
    LawPowerSeries.extendToAdjoin_radius A hr0 hG hr1, rfl, rfl, fun t ht => LawPowerSeries.extendToAdjoin_isTight_iff A hr0 hG hr1 t ht,
    fun N a z j Φ Φ' ha hΦ hzL hz hΦΦ hb => LawPowerSeries.isFormalFlowFamily_extendToAdjoin A hr0 hG hr1 ha hΦ hzL hz hΦΦ hb⟩
  obtain ⟨i, hi⟩ := hf
  have hfb : f = LawPowerSeries.adjoinedElement b i := Subtype.ext hi.symm
  rw [hfb]
  exact LawPowerSeries.seriesExtensionAlgHom_adjoinedElement A hr0 hG i

end Desingularization.SemistableReduction.FormalFlows
