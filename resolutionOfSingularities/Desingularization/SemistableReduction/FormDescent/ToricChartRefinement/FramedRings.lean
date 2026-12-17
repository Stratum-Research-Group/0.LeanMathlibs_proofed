import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ValuationTowerLemmas
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CubeFamilyProperties
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalChartInputs
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalToroidalization
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

open Desingularization.SemistableReduction.LevelSubrings (NormalizationIsFG HasBoundedNonunitsAndRankOneGenerizations FieldExtensionProperty FieldExtensionPropertyPosChar)

theorem framedRingProperties : FramedRingProperties.{u} := by
  intro _ _ _ _ _ _ g _ L LB Lv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.weightedBound_and_gaussExtension_of_cubeFamilyProperties g.vE L.base L.hCoeffSpan L.hSeriesExtension L.qcen L.extLev
      L.tower_basic L.famL L.famC L.calcu L.existsUniqueGaussPoint
      LB.gDimPt LB.gMonoForm LB.gTaylorPt LB.gSepBasis LB.gGoodChart LB.ptF LB.wordCube
      LB.qGrad LB.qCharts LB.coherent_normalized_blowup
      Lv.etale_series_of_level Lv.mBd Lv.yPrime
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
