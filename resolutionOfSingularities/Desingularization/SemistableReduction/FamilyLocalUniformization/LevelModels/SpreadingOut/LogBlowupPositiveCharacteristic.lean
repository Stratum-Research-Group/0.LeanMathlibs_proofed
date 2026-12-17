import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogChartProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegralityOverNormalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EssFiniteTypeOfFGFractionField
open scoped NNReal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem frameOfSpreadingOutTrivialGrading : Desingularization.SemistableReduction.LevelSubrings.FrameOfSpreadingOutTrivialGrading.{u} := by
  intro p _ kk _ _ _ g K _ _ L X s hH
  exact Desingularization.SemistableReduction.LevelSubrings.exists_frame_trivialGrading_of_isGoodOffSpecialFiber (Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p) L X s hH

theorem existsEnlargementIntegralUpToUniformizer : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsEnlargementIntegralUpToUniformizer.{u} := by
  intro p _ kk _ _ _ g K _ _ A hA hF
  haveI : IsAlgClosed g.Eb := g.ground.1
  haveI : CharP g.Eb p := charP_of_injective_algebraMap (algebraMap kk g.Eb).injective p
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_fg_uniformizer_pow_mul_mem_of_isIntegral g (Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite g.Eb p) K A hA hF

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
