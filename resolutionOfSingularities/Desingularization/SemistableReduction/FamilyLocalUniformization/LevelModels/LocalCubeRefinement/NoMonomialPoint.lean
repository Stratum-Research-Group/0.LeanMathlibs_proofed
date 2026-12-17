import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.LocalCubeRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NoMonomialPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LocalCubeRefinement
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem localConclusion_of_noMonomialPoint_of_thetaCube : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalConclusionOfNoMonomialPointOfThetaCube.{u} :=
  fun _ _ _ _ _ _ g _ S0 hCellDecomp n th => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.localConclusionOfNoMonomialPoint_of_existsThetaCube g.vE n hCellDecomp.cells hCellDecomp.homComp th hCellDecomp.axFin S0.gext

theorem localConclusionAll_of_noMonomialPoint : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalConclusionAllOfNoMonomialPoint.{u} :=
  fun _ _ _ _ _ _ g _ L S0 S2 hCellDecomp n ax =>
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.localCubeRefinementOfDimLe_of_localConclusions g.vE n hCellDecomp.lcMon ax L.standardTowerProperties L.famL L.famC L.calcu S0.gaussCube S2.rhoF L.existsUniqueGaussPoint L.gaussPointSeparation

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
