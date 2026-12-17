import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.PresentationLocalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.UnitLocusRestriction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.UnitCoverByCharts
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem existsLevelCharts_of_existsUnitCoverByCharts {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties kk) (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties kk)
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription kk) (hBS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE)
    (hCL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelChartOfChart g) (hCS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsUnitCoverByCharts g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelCharts g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelCharts_of_levelFrameRestrictsToUnitLocus hB hV hI hN hBS hVS hCL hCS (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFrameRestrictsToUnitLocus hB hV hI hN)

theorem existsLevelCharts_of_existsLevelChartOfChart {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties kk)
    (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties kk) (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription kk) (hBS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE)
    (hCL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelChartOfChart g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelCharts g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsLevelCharts_of_existsUnitCoverByCharts hB hV hI hN hBS hVS hCL (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsUnitCoverByCharts g)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
