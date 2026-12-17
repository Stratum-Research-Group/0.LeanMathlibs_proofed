import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.FamilyHypotheses
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelFrameExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelCharts
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.RelativeUnitAtVerticalPoints
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelModelPoints
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LogChartAtSemistablePoint
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.AttainedMaxAbsValue
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.GoodSetLevelModel
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure LevelLogChartsTowerNormalUnitConditions {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop where
  chartsDown : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelCharts g
  existsLogChartMultOne : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartOfMultOne g
  existsLogChartSemistable : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartAtSemistablePoint g
  towerNorm : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StableIdealNormFormula g
  unitV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitRadiusOfVerticalOverGood g

structure LogChartHypotheses {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop where
  icl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties g.vE
  stabBasicO : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStablePropertiesCoherentRadicalClosure g.vE
  chartGood : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood (vk := g.vE)
  chartExpInj : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ChartExponentMemUnitFaceGroup (vk := g.vE)
  expInj : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ExponentEqZeroOfIsUnitTerm (vk := g.vE)
  sncIff : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SemistableIffSimplexMonoid (vk := g.vE)

def LevelLogChartsTowerNormalUnitForAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelLogChartsTowerNormalUnitConditions g
def LogChartHypothesesForAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogChartHypotheses g

theorem levelStructureAndSemistable_of_levelLogChartsTowerNormalUnit (hEventuallyFrameSpreadsOut : Desingularization.SemistableReduction.LevelSubrings.EventuallyFrameSpreadsOut.{u}) (hExistsCommonLevel : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCommonLevel.{u}) (hs : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IntegralModelHypothesesForAllGrounds.{u}) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FamilyHypothesesForAllGrounds.{u}) (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogChartHypothesesForAllGrounds.{u})
    (hk : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelLogChartsTowerNormalUnitForAllGrounds.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStructureAndSemistableForAllGrounds.{u} := fun p _ kk _ _ _ g =>
  have o := hs p kk g
  have o2 := h2 p kk g
  have h3g := h3 p kk g
  have l := hk p kk g
  ⟨⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelModel_of_existsLevelFrame_existsLevelChain (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelFrame_of_eventuallyFrameSpreadsOut p hEventuallyFrameSpreadsOut g o.base o.var o2.2.2.1 o2.2.2.2.1 o.idls h3g.icl)
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelChain_of_existsLevelCharts l.chartsDown (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.relativeUnitAtVerticalPoints_of_isAlgClosed p hExistsCommonLevel (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusIsVariety_of_goodLocusIsOpen g o.var o.idls o.model o.goodOpen))),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelModelPointsCorrespond g, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalSncPointsGoodOrSemistable_of_logCharts g l.existsLogChartMultOne l.existsLogChartSemistable h3g.chartGood h3g.chartExpInj h3g.expInj h3g.sncIff,
      l.towerNorm, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.localizationIsLevelModel_of_stableIdealNormFormula l.towerNorm⟩,
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelModelWithGoodSetOfPremises_of_unitRadiusOfVerticalOverGood p kk g o.var o.idls h3g.stabBasicO l.unitV⟩

theorem strictSemistableOfAlgClosed_of_levelLogChartsTowerNormalUnit (hEventuallyFrameSpreadsOut : Desingularization.SemistableReduction.LevelSubrings.EventuallyFrameSpreadsOut.{u}) (hExistsCommonLevel : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCommonLevel.{u}) (hs : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IntegralModelHypothesesForAllGrounds.{u}) (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TowerPropertiesAndLogTaylorCalculusForAllGrounds.{u}) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FamilyHypothesesForAllGrounds.{u})
    (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogChartHypothesesForAllGrounds.{u}) (hk : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelLogChartsTowerNormalUnitForAllGrounds.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictSemistableOfAlgClosed.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.strictSemistableOfAlgClosed_of_levelStructureAndSemistable hs hc h2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStructureAndSemistable_of_levelLogChartsTowerNormalUnit hEventuallyFrameSpreadsOut hExistsCommonLevel hs h2 h3 hk)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
