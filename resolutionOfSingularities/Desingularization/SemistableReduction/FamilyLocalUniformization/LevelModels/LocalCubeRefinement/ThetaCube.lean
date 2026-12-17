import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalCubeRefinement.NoMonomialPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.ThetaCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NormalizationLocalRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.PurelyTranscendentalAppend
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem exists_thetaCube_of_directionConclusions : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsThetaCubeOfDirectionConclusions.{u} :=
  fun _ _ _ _ _ _ g _ L S0 S2 hCellDecomp n k3 k4 =>
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.existsThetaCube_of_coordinateTranslationDataExists g.vE n L.standardTowerProperties L.famL L.famC L.calcu L.qcen S0.gext S0.reg S0.cubeCen
      S2.modelAt S0.torKeep S0.gaussCube
      (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationAdjoin.localRingOfNormalizationAdjoinUnion_of_specLocalization g.vE L.base) Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationAdjoin.purelyTranscendentalAppend L.cancel
      k3 k4 hCellDecomp.axSet

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
