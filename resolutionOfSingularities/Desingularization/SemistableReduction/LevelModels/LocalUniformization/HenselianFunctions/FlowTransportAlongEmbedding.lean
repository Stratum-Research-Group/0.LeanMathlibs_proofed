import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowFamilyTransport
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem flowTransportsAlongEmbedding_of_isUltrametricDist (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    FlowTransportsAlongEmbedding k Ω := by
  intro _ _ _ _ L A Q hQ hQc hlaw
  refine ⟨SeriesTransport.transportAlongEmbedding Q A hQ hQc hlaw, ⟨rfl, fun f f' e hf' => ?_⟩, fun B hB hS => SeriesTransport.centerSubalgebra_imageSubalgebra_eq_localizationAtCenter Q A hQ hB hS,
    fun N a z' j Φ Φ₁ S π hΦ hSgS hΦS hz'S hz' haS htail hπ1 hπc hπa hπQ hΦ₁ hfix =>
      SeriesTransport.isFlowFamily_transportAlongEmbedding Q A hQ hQc hlaw hΦ hSgS hΦS hz'S hz' haS htail hπ1 hπc hπa hπQ hΦ₁ hfix⟩
  have h : f' = SeriesTransport.equivFieldRange Q f := Subtype.ext hf'
  rw [h]
  exact SeriesTransport.seriesCoeff_transportSeriesMap Q A.τ e f

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
