import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LogChartHypotheses
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure LevelLogChartsUnitConditions {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop where
  chartsDown : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelCharts g
  existsLogChartMultOne : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartOfMultOne g
  existsLogChartSemistable : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartAtSemistablePoint g
  unitV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UnitRadiusOfVerticalOverGood g

def LevelLogChartsUnitConditionsForAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelLogChartsUnitConditions g

theorem strictSemistableOfAlgClosed_of_levelLogChartsUnitConditions (hEventuallyFrameSpreadsOut : Desingularization.SemistableReduction.LevelSubrings.EventuallyFrameSpreadsOut.{u}) (hLA : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCommonLevel.{u}) (hs : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IntegralModelHypothesesForAllGrounds.{u}) (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TowerPropertiesAndLogTaylorCalculusForAllGrounds.{u}) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FamilyHypothesesForAllGrounds.{u})
    (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogChartHypothesesForAllGrounds.{u}) (hk : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelLogChartsUnitConditionsForAllGrounds.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictSemistableOfAlgClosed.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.strictSemistableOfAlgClosed_of_levelLogChartsTowerNormalUnit hEventuallyFrameSpreadsOut hLA hs hc h2 h3 fun p _ kk _ _ _ g =>
    ⟨(hk p kk g).chartsDown, (hk p kk g).existsLogChartMultOne, (hk p kk g).existsLogChartSemistable,
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stableIdealNormFormula_of_torusPresentationProperties kk g (h2 p kk g).2.2.2.1 (h2 p kk g).2.2.1 (hs p kk g).base (hs p kk g).var (h3 p kk g).icl, (hk p kk g).unitV⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
