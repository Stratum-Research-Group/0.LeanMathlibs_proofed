import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.LocalCubeRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LogTaylorCalculusConsequences
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem localBlowupProperties : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsPropertiesForAllValuedGrounds.{u} := by
  intro _ _ _ _ _ _ g _ L LB Lv S0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.consequences_of_separableAlgebraicityOfWords g.vE L.base L.seriesExpansion_exists L.hSeriesHomExtension L.keep L.standardTowerProperties L.famC L.calcu L.existsUniqueGaussPoint
      LB.valuation_point LB.gauss LB.normalizedBlowup_properties LB.goodDesc LB.commBall LB.var LB.model LB.idls LB.closeGen
      LB.chainProperties LB.stability LB.chainLifts' LB.extUp
      LB.valTest LB.gGoodChart LB.gChartGood LB.gTaylorPt LB.gReparam LB.selfModel LB.subm
      LB.normFin
      Lv.contrFGle S0.gr S0.bdUp S0.reg S0.algW
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
