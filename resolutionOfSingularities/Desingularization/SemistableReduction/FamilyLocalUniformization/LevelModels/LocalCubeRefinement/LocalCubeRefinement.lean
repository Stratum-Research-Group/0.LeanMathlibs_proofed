import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.LocalCubeRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogChartConditions
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem localCubeRefinementIngredients : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalCubeRefinementConditions.{u} := by
  intro _ _ _ _ _ _ g _ L LB _ S0 S2
  obtain ⟨h1, h2, h3, h4, h5⟩ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.logChartConditions_of_properties g.vE L.base L.seriesExpansion_exists L.hSeriesHomExtension L.keep L.qcen L.standardTowerProperties L.famL L.famC L.calcu
    LB.var LB.idls LB.icl LB.normalizedBlowup_properties LB.model LB.valuation_point LB.grad LB.gMonoForm LB.gExpInj LB.tor LB.chainProperties LB.qGrad LB.qCharts LB.homCoord
    LB.sncRef LB.diffExt' LB.monoQuot LB.cube_properties
    S0.gr S0.gext S0.reg S0.axComp S0.gaussCube S0.cubeCen S0.copyIso S0.normCont
    S2.unitMon S2.pDataAt S2.condBall S2.rhoF S2.rhoBall S2.keepNorm
  exact ⟨h1, h2, h3, h4, h5⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
