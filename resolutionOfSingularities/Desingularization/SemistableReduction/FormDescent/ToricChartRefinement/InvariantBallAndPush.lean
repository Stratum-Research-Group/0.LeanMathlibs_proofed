import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ValuationTowerLemmas
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ChartAfterGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ToricRefinement
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalChartInputs
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalToroidalization
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem invariantBallAndPushProperties : InvariantBallAndPushProperties.{u} := by
  intro _ _ _ _ _ _ g _ L LB _ S0
  obtain ⟨h1, h2⟩ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.consequences_of_gaussExtensionProperties g.vE L.base L.hCoeffSpan L.hSeriesExtension L.keep LB.gMLocal LB.commBall
    S0.gr S0.reg S0.gext
  exact ⟨h1, h2⟩

theorem coordinateCaseInvariantBall : CoordinateCaseInvariantBall.{u} := by
  intro _ _ _ _ _ _ g _ L Lv S0 tor S2 hBallPush n kt
  exact Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant.of_existsChartAfterGaussExtension (vk := g.vE) n kt tor S2.local_blowup S2.keepNorm hBallPush.ballGaussPointProperties S0.reg
    S0.gext S0.gr L.base L.hCoeffSpan L.hSeriesExtension L.keep Lv.transLev

theorem coordinateCasePushed : CoordinateCasePushed.{u} := by
  intro _ _ _ _ _ _ g _ L Lv S0 tor S2 hBallPush n kt
  exact Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.directionConclusionOfNotBallInvariant_of_toricRefinement g.Eb (vk := g.vE) n L.base S0.gext L.hSeriesExtension S0.gr S0.reg hBallPush.ballGaussPointProperties
    S0.axComp S2.denBd' S0.algW hBallPush.ballCar kt tor S2.local_blowup S2.keepDown S2.visDown S2.keepUp
    S2.awayNormal S0.liftVars S0.varsSnoc S0.axisUp S0.centreEx Lv.transLev

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
