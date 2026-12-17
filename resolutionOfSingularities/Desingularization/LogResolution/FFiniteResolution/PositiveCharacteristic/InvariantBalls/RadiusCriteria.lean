import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BoundCriterion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallRadius
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem rhoCriteria_of_taylorMapsSubstitute (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hGaussBoundRules : GaussBoundRules k) (hBU : BoundedPassesToBlowup k)
    (hCond : NormConstantOnBallIff k) (hTS : RhoCriteria.TaylorMapsSubstitute k) (hCB : RhoCriteria.CommuteMovesBounded k) (hGE : RhoCriteria.ExistsGaussPoint k)
    (hGT : RhoCriteria.GaussPointMemTube k) : RhoCriteria k :=
  ⟨BallRadius.hasBallRadius_iff_exists_monomials hL hC, BallRadius.hasBallRadius_of_isLogBlowupPoint hL hC, BallRadius.hasBallRadius_of_movesVisibly hL hC hGaussBoundRules hBU hF.seriesExpansion_exists,
    fun A t W J z ζ ht hW hJ hz hg =>
      ⟨fun hGd hPr => RhoCriteria.isDominatedAt_of_isGaussPoint hL hF hC A W J z ζ hW hJ hz hg hGd hPr,
       RhoCriteria.rho_of_isGaussPoint (BallRadius.hasBallRadius_iff_exists_monomials hL hC) hL hF hC hTS hCB hGE hGT hCond hGaussBoundRules A t W z ζ ht hW hz hg⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
