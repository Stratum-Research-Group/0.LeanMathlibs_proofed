import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.LocalCubeRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CubeFamilyProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem cubeSystemBasicProperties : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicPropertiesForAllValuedGrounds.{u} := by
  intro _ _ _ _ _ _ g _ L LB Lv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.weightedBound_and_gaussExtension_of_cubeFamilyProperties g.vE L.base L.seriesExpansion_exists L.hSeriesHomExtension L.qcen L.extLev
      L.standardTowerProperties L.famL L.famC L.calcu L.existsUniqueGaussPoint
      LB.gDimPt LB.gMonoForm LB.gTaylorPt LB.gSepBasis LB.gGoodChart LB.valuation_point LB.wordCube
      LB.qGrad LB.qCharts LB.cube_point_normalizedBlowup_properties
      Lv.etale_series_have_coeffs_in_fieldOfDefinition Lv.mBd Lv.yPrime
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
