import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.MoveOfLevelMaps
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NonunitNormBound
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NonunitNormBound
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem normBoundOfNonunitsAtLocalization_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormBoundOfNonunitsAtLocalization g.vE := by
  intro K _ _ η A p hA hp hc K₀ hK₀
  obtain ⟨L₀, rfl⟩ := (fieldFormRange_iff_isLevel kk g K).2 K₀ hK₀
  obtain ⟨L, h0, hch, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₀ A hA 0
  obtain ⟨c, hc1, hb⟩ := nonunitNormBoundOverForm kk g K L A p hA hp hch η hc
  refine ⟨c, hc1, fun f hf hf0 => ?_⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp (h0.2 hf0)
  refine hb y ⟨hf.1, fun ⟨_, hy0, hi⟩ => hf.2 ⟨hf.1, fun h => hy0 (by rwa [map_eq_zero] at h), ?_⟩⟩
  have hmem : L.incl y⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := hi
  rwa [map_inv₀] at hmem

end Desingularization.SemistableReduction.LevelIdeals
