import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltValuationBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormValuation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PolynomialGaussNormSup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltDistRadius
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemma
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaConstNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaLinearTerm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaClosedBall
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (n : ℕ)

theorem untiltNormalForm : UntiltNormalForm V := untiltNormalForm_of_wittIsAdicComplete V (wittIsAdicComplete V)

theorem untiltNormIsValuation : UntiltNormIsValuation V := untiltNormIsValuation_of_untiltNormalForm V (untiltNormalForm V) (valLeOfTeichmullerMulUnitMem V)

theorem quotSpanEquivUntiltQuot : QuotSpanEquivUntiltQuot V := quotSpanEquivUntiltQuot_of_untiltNormIsValuation V (untiltNormIsValuation V)

theorem untiltNormSymmUltrametric : UntiltNormSymmUltrametric V := untiltNormSymmUltrametric_of_untiltNormIsValuation V (untiltNormIsValuation V)

theorem existsBallPoint : ExistsBallPoint V n := existsBallPoint_of_wittIsAdicComplete V (wittIsAdicComplete V) n

theorem ballPointUnique : BallPointUnique V n := ballPointUnique_of_wittIsAdicComplete V (wittIsAdicComplete V) n

theorem windowLemmaUnitBall : WindowLemmaUnitBall V n :=
  windowLemmaUnitBall_of_untiltNormIsValuation V n (untiltNormIsValuation V) (existsBallPoint V n) (polynomialGaussNormLeSup V n) (isDistinguishedSubTeichmuller V)

theorem windowLemmaOpenBall : WindowLemmaOpenBall V n :=
  windowLemmaOpenBall_of_windowLemmaUnitBall V n (windowLemmaUnitBall V n) (existsBallPoint V n) (ballPointUnique V n)

theorem untiltDistLeMulRadius : UntiltDistLeMulRadius V n := untiltDistLeMulRadius_of_untiltNormIsValuation V n (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V)

theorem schwarzLemma : SchwarzLemma V n :=
  schwarzLemma_of_windowLemmaOpenBall V n (windowLemmaOpenBall V n) (untiltNormIsValuation V) (untiltNormSymmUltrametric V) (untiltDistLeMulRadius V n) (isDistinguishedSubTeichmuller V)
    (existsBallPoint V n) (ballPointUnique V n)

theorem schwarzLemmaConstNorm : SchwarzLemmaConstNorm V n :=
  schwarzLemmaConstNorm_of_schwarzLemma (untiltNormIsValuation V) (isDistinguishedSubTeichmuller V) (schwarzLemma V n)

theorem schwarzLemmaLinearTerm : SchwarzLemmaLinearTerm V n :=
  schwarzLemmaLinearTerm_of_windowLemma V n (windowLemmaUnitBall V n) (windowLemmaOpenBall V n) (untiltNormIsValuation V) (untiltNormSymmUltrametric V) (untiltDistLeMulRadius V n)
    (isDistinguishedSubTeichmuller V)

theorem windowLemmaClosedBall : WindowLemmaClosedBall V n := windowLemmaClosedBall_of_windowLemmaOpenBall V n (windowLemmaOpenBall V n)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties
