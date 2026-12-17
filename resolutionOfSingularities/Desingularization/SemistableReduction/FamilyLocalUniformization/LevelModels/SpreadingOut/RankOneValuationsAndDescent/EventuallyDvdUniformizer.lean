import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationOfLevelForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DefinedOverMonotone
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem eventuallyDvdUniformizer_of_eventuallyLevelFormIsLocalization (hcs : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelFormIsLocalizationOfFG.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.{u} := by
  intro kk _ _ g K _ _ A hA hF
  obtain ⟨L₁, h1⟩ := hcs kk g K A hA hF
  obtain ⟨L₂, h12, hc2, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} L₁ A hA 0
  refine ⟨L₂, fun L hL x hx hall => ?_⟩
  have hc : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A := (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K L₂ L hL).1 A hc2
  obtain ⟨A', hfg, hfr, hloc⟩ := h1 L (h12.trans hL)
  have h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsChartSpread L A A' := ⟨hfg, hfr, hloc⟩
  obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_trdeg_eq_natCast_of_fg hfg hfr
  haveI := h.isNoetherianRing_normalizationOfLevelForm
  haveI := h.isIntegrallyClosed_normalizationOfLevelForm
  haveI := h.isFractionRing_normalizationOfLevelForm
  have hϖ : g.vE L.ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 L.ne
  obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.normalEqInfLocalizationsHeightOne (L.familyNormalizationOfLevelForm A) L.formField (x * L.formUniformizer⁻¹) (fun q hq hh => by
    by_cases hp : (⟨L.formUniformizer, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_normalizationOfLevelForm_of_mem_subfieldIntegers L A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.formUniformizer_mem_subfieldIntegers L)⟩ : L.familyNormalizationOfLevelForm A) ∈ q
    · obtain ⟨w, d, hw, -, -, hx'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_isVertexValuation_of_height_eq_one hc h hN q hq hh hp
      obtain ⟨a, b, hb, e⟩ := hx' (x * L.formUniformizer⁻¹) (by
        rw [map_mul, map_mul, map_inv₀, map_inv₀, L.embedding_formUniformizer_eq_uniformizer, hw.1]
        exact (mul_inv_le_iff₀ (pos_iff_ne_zero.2 hϖ)).2 (by rw [one_mul]; exact hall w hw))
      exact ⟨a, b, hb, e⟩
    · exact ⟨⟨x, hx⟩, ⟨L.formUniformizer, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_normalizationOfLevelForm_of_mem_subfieldIntegers L A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.formUniformizer_mem_subfieldIntegers L)⟩, hp,
        inv_mul_cancel_right₀ L.formUniformizer_ne_zero_of_form x⟩)
  refine ⟨a, a.2, ?_⟩
  have e : x * L.formUniformizer⁻¹ = (a : L.formField) := ha
  rw [← e, mul_comm x, mul_inv_cancel_left₀ L.formUniformizer_ne_zero_of_form]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
