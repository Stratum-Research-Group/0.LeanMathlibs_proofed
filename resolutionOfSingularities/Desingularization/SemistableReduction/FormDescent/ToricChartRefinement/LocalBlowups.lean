import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ValuationTowerLemmas
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LogTaylorCalculusConsequences
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalChartInputs
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalToroidalization
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem localBlowupProperties : LocalBlowupProperties.{u} := by
  intro _ _ _ _ _ _ g _ L LB Lv S0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.consequences_of_separableAlgebraicityOfWords g.vE L.base L.hCoeffSpan L.hSeriesExtension L.keep L.tower_basic L.famC L.calcu L.existsUniqueGaussPoint
      LB.ptF LB.gauss LB.normalized_blowup LB.goodDesc LB.commBall LB.var LB.model LB.idls LB.closeGen
      LB.chF LB.stabF LB.chainLifts' LB.extUp
      LB.valTest LB.gGoodChart LB.gChartGood LB.gTaylorPt LB.gReparam LB.selfModel LB.subm
      LB.normFin
      Lv.contrFGle S0.gr S0.bdUp S0.reg S0.algW
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
