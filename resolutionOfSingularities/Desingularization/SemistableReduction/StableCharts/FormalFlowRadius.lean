import Desingularization.SemistableReduction.StableCharts.AdjoinTupleHenselization
import Desingularization.SemistableReduction.StableCharts.GroupLawOfAlgEquiv
import Desingularization.SemistableReduction.StableCharts.GroupFamilyTowers
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.BoundedCoefficients

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem formalFlowRadiusProperties (hE1 : ExistsChartExpNegEpsOneOfNotPosCorank k Ω) : FormalFlowRadiusProperties k Ω := by
  intro _ _ _ hBig L A
  have hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := hBig.triv
  have hw : Desingularization.SemistableReduction.ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := fun c hc => by
    show ‖algebraMap k Ω c‖₊ = 1
    ext; simpa using hk c hc
  refine ⟨isNormNonincreasingOnDisc_radius A, fun hF hE => radius_pos A hBig hF hE, fun hth g hg => exists_finset_radius_lt_mul_of_isTransport A hth g hg, exists_finset_radius_le_of_isTight A,
    fun hE hPC => isTight_radius_or_radius_eq_radiusBound A hBig (fun B hB => hE1 hk L hE hPC B hB) hE, ?_⟩
  intro N a z j hG hzex hz
  obtain ⟨z', hzz, hzfix⟩ := hzex
  subst hzz
  obtain ⟨g, hg, hgL, hga⟩ := exists_algEquiv_isometry_extends_translateAlgHom A hG z' j hz hBig
  let Φ : IsometricFamily L a := ⟨g, hg, hga, image_henselization_adjoinTuple_eq A hG z' j hz hw g hg hgL hga hzfix⟩
  refine ⟨Φ, ⟨fun f hf => ?_, fun f hf => ?_⟩, isGroupLaw_of_toAlgEquiv_eq_translateAlgHom A hG z' j hz hzfix Φ hgL,
    fun hnt f hfL hf0 => ?_⟩
  · show HasSum _ (g f)
    rw [hgL, translateAlgHom_of_mem_localSubalgebra A hG z' j hz hf]
    exact hasSum_axisSeries A (coeffBounded_of_mem_localSubalgebra A hf) (nnnorm_mul_le_one_mul A hG z' j hz) (nnnorm_lt_one A z' hz)
  · have hfz : f = z' := Subtype.ext hf
    subst hfz
    refine ⟨hzfix, ?_⟩
    show g f = f
    rw [hgL, translateAlgHom_apply_of_toPowerSeries_eq_C A hG f j hz hzfix]
  · show ‖g f - f‖ < ‖f‖
    have h1 := nnnorm_translateAlgHom_sub_lt_of_not_isTight A hG z' j hz hnt ⟨f, hfL⟩ hf0
    rw [← hgL] at h1
    exact_mod_cast h1

end Desingularization.SemistableReduction.FormalFlows
