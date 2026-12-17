import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawOfShift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HahnGroundTowers
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedCoefficients

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem formalFlowRadiusProperties_of_existsChartExpNegEpsEqOne (hE1 : ExistsChartExpNegEpsEqOne k Ω) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) : FormalFlowRadiusProperties k Ω := by
  intro _ _ _ hBig L A
  have hw : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω) := Or.inr hBig.ground
  refine ⟨isContractiveOnDisc_radius A, fun hF hE => radius_pos A hBig hDiv hF hE, fun hth g hg => exists_finset_radius_lt_mul_of_isTransportAlong A hth g hg, exists_finset_radius_le_of_isTightAt A,
    fun hE hPC => isTightAt_radius_or_radius_eq_radiusBound A hBig hDiv (fun B hB => hE1 hBig.ground L hE hPC B hB) hE, ?_⟩
  intro N a z j hG hzex hz
  obtain ⟨z', hzz, hzfix⟩ := hzex
  subst hzz
  obtain ⟨g, hg, hgL, hga⟩ := exists_algEquiv_norm_eq_extending_shiftAlgHom A hG z' j hz hBig
  let Φ : ParameterFamily L a := ⟨g, hg, hga, image_henselization_adjoinParams_eq A hG z' j hz hw g hg hgL hga hzfix⟩
  refine ⟨Φ, ⟨fun f hf => ?_, fun f hf => ?_⟩, hasGroupLaw_of_aut_eq_shiftAlgHom A hG z' j hz hzfix Φ hgL,
    fun hnt f hfL hf0 => ?_⟩
  · show HasSum _ (g f)
    rw [hgL, shiftAlgHom_apply_of_mem_axisRing A hG z' j hz hf]
    exact hasSum_evalSeries A (coeffBounded_one_of_mem_axisRing A hf) (nnnorm_mul_gaussTuple_le A hG z' j hz) (nnnorm_scale_lt_one A z' hz)
  · have hfz : f = z' := Subtype.ext hf
    subst hfz
    refine ⟨hzfix, ?_⟩
    show g f = f
    rw [hgL, shiftAlgHom_eq_self_of_toPowerSeries_eq_C A hG f j hz hzfix]
  · show ‖g f - f‖ < ‖f‖
    have h1 := nnnorm_shiftAlgHom_sub_lt_of_not_isTightAt A hG z' j hz hnt ⟨f, hfL⟩ hf0
    rw [← hgL] at h1
    exact_mod_cast h1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
