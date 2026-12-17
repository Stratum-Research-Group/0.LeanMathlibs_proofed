import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.MoveOfLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonunitValuationBound
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NonunitNormBound
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem normBoundOfNonunitsAtLocalization_valuedGround {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormBoundOfNonunitsAtLocalization g.vE := by
  intro K _ _ η A p hA hp hc K₀ hK₀
  obtain ⟨L₀, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbedding_isFiniteSubfieldCorrespondence kk g K).2 K₀ hK₀
  obtain ⟨L, h0, hch, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ A hA 0
  obtain ⟨c, hc1, hb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonunit_valuation_bounded_at_level kk g K L A p hA hp hch η hc
  refine ⟨c, hc1, fun f hf hf0 => ?_⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp (h0.2 hf0)
  refine hb y ⟨hf.1, fun ⟨_, hy0, hi⟩ => hf.2 ⟨hf.1, fun h => hy0 (by rwa [map_eq_zero] at h), ?_⟩⟩
  have hmem : L.incl y⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := hi
  rwa [map_inv₀] at hmem

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
