import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelLogChartUnitConditions
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.GoodSetLevelModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.UnitRadiusOverGood
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelChartsOfUnitCover
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizedBlowupLevel
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure LiftedLevelLogChartConditions {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop where
  chartLift : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelChartOfChart g
  existsLogChartMultOne : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartOfMultOne g
  existsLogChartSemistable : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLogChartAtSemistablePoint g

def LiftedLevelLogChartConditionsForAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LiftedLevelLogChartConditions g

theorem strictSemistableOfAlgClosed_of_liftedLevelLogChartConditions (hLA : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCommonLevel.{u}) (hs : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IntegralModelHypothesesForAllGrounds.{u}) (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TowerPropertiesAndLogTaylorCalculusForAllGrounds.{u}) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FamilyHypothesesForAllGrounds.{u})
    (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogChartHypothesesForAllGrounds.{u}) (hk : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LiftedLevelLogChartConditionsForAllGrounds.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictSemistableOfAlgClosed.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.strictSemistableOfAlgClosed_of_levelLogChartsUnitConditions Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallyFrameSpreadsOut hLA hs hc h2 h3 fun p _ kk _ _ _ g =>
    ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelCharts_of_existsLevelChartOfChart (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk)
        (hs p kk g).base (hs p kk g).var (hk p kk g).chartLift,
      (hk p kk g).existsLogChartMultOne, (hk p kk g).existsLogChartSemistable, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.unitRadiusOfVerticalOverGood_of_charP p kk g⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
