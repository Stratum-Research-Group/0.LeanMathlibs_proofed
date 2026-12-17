import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinExtensionFlowFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem flowExtendsToGaussExtension (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    FlowExtendsToGaussExtension k Ω := by
  intro _ _ _ _ L A m b r hr hG
  have hr0 : ∀ i, 0 < r i := fun i => (hr i).1
  have hr1 : ∀ i, r i ≤ 1 := fun i => (hr i).2
  refine ⟨LawPowerSeriesCoefficients.adjoinExtension A hr0 hG hr1, ⟨rfl, fun f e => LawPowerSeriesCoefficients.seriesCoeff_extendedSeriesAlgHom_baseInclusion A hr0 hG e f, fun f hf => ?_⟩,
    LawPowerSeriesCoefficients.adjoinExtension_radius A hr0 hG hr1, rfl, rfl, fun t ht => LawPowerSeriesCoefficients.adjoinExtension_isTightAt_iff A hr0 hG hr1 t ht,
    fun N a z j Φ Φ' ha hΦ hzL hz hΦΦ hb => LawPowerSeriesCoefficients.isFlowFamily_adjoinExtension A hr0 hG hr1 ha hΦ hzL hz hΦΦ hb⟩
  obtain ⟨i, hi⟩ := hf
  have hfi : f = LawPowerSeriesCoefficients.adjoinedElem b i := Subtype.ext hi.symm
  subst hfi
  exact LawPowerSeriesCoefficients.extendedSeriesAlgHom_adjoinedElem A hr0 hG i

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
