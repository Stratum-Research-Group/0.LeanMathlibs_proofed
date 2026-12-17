import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ValuationTowerLemmas
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogChartConditions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalChartInputs
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalToroidalization
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

open Desingularization.SemistableReduction.LevelSubrings (NormalizationIsFG HasBoundedNonunitsAndRankOneGenerizations FieldExtensionProperty FieldExtensionPropertyPosChar)

theorem cellProperties : CellProperties.{u} := by
  intro _ _ _ _ _ _ g _ L LB _ S0 S2
  obtain ⟨h1, h2, h3, h4, h5⟩ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.logChartConditions_of_properties g.vE L.base L.hCoeffSpan L.hSeriesExtension L.keep L.qcen L.tower_basic L.famL L.famC L.calcu
    LB.var LB.idls LB.icl LB.normalized_blowup LB.model LB.ptF LB.grad LB.gMonoForm LB.gExpInj LB.tor LB.chF LB.qGrad LB.qCharts LB.homCoord
    LB.sncRef LB.diffExt' LB.monoQuot LB.cube_properties
    S0.gr S0.gext S0.reg S0.axComp S0.gaussCube S0.cubeCen S0.copyIso S0.normCont
    S2.unitMon S2.pDataAt S2.condBall S2.rhoF S2.rhoBall S2.keepNorm
  exact ⟨h1, h2, h3, h4, h5⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
