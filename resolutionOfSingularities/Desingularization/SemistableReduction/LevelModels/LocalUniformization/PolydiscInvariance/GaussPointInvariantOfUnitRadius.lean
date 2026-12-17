import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialBoundCharacterization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallRadiusMonomialRoot
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem rhoCharacterization_of_existsGaussPoint (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hBU : BoundedOnBlowupAndDivisors vk)
    (hCond : NormConstantOnBallIff vk) (hTS : RhoCharacterization.TaylorMapsAreMutualSubstitutions vk) (hCB : RhoCharacterization.WeightedBoundCommutes vk) (hGE : RhoCharacterization.ExistsGaussPoint vk)
    (hGT : RhoCharacterization.GaussPointMemTube vk) : RhoCharacterization vk :=
  ⟨BallRadiusMonomialRoot.ballRadiusIsMonomialRoot_iff hL hC, BallRadiusMonomialRoot.ballRadiusIsMonomialRoot_of_isPointOfLogBlowup hL hC, BallRadiusMonomialRoot.ballRadiusIsMonomialRoot_of_movesVisibly hL hC hWeightedBoundProperties hBU hF.seriesExpansion_exists,
    fun A t W J z ζ ht hW hJ hz hg =>
      ⟨fun hGd hPr => RhoCharacterization.boundsIdealAt_of_isGaussPoint hL hF hC A W J z ζ hW hJ hz hg hGd hPr,
       RhoCharacterization.supNormOnBall_le_idealNorm_of_isGaussPoint (BallRadiusMonomialRoot.ballRadiusIsMonomialRoot_iff hL hC) hL hF hC hTS hCB hGE hGT hCond hWeightedBoundProperties A t W z ζ ht hW hz hg⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
