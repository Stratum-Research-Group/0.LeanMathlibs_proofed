import Desingularization.SemistableReduction.StableCharts.TransportedFormalFlowFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization

theorem coordinateFamilyTransport (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    CoordinateFamilyTransport k Ω := by
  intro _ _ _ _ L A Q hQ hlaw
  refine ⟨FieldRangeTransport.transportToFieldRange Q A hQ hlaw, ⟨rfl, fun f f' e hf' => ?_⟩, fun B hB hS => FieldRangeTransport.coe_centerSubalgebra_axisRingImage Q A hQ hB hS,
    fun N a z' j Φ Φ₁ S π hΦ hSgS hΦS hz'S hz' haS htail hπ1 hπc hπa hπQ hΦ₁ hfix =>
      FieldRangeTransport.isFormalFlowFamily_transportToFieldRange Q A hQ hlaw hΦ hSgS hΦS hz'S hz' haS htail hπ1 hπc hπa hπQ hΦ₁ hfix⟩
  have h : f' = FieldRangeTransport.equivFieldRange Q f := Subtype.ext hf'
  rw [h]
  exact FieldRangeTransport.powerSeriesCoeff_transportedSeriesMap Q A.τ e f

end Desingularization.SemistableReduction.FormalFlows
