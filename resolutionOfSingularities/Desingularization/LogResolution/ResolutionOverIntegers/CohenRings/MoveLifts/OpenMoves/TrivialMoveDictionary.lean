import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryAssembly
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.LiesOverSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveSourceBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveTargetBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.LiftMoveOfBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.TorusMovesOfMoveRelation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.FiberConnectedness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ChartSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.AdmissibleRadiusNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveReductionCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveOfRadius
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]

theorem existsDictRelOfLocalRing (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) : ExistsDictRelOfLocalRing Vp Λ kb :=
  existsDictRelOfLocalRing_of_ballConditions Vp Λ kb (memBallOfLiesOverSamePoint Vp Λ kb (chartNormEqUntiltNormPow Vp Λ kb))
    (ballStepsOfOpenMoveSource Vp Λ kb (chartNormEqUntiltNormPow Vp Λ kb) (radiusNormPowEqVarpiOfAdmissible Vp Λ kb) (reductionCongModOfOpenMoveSource Vp Λ kb))
    (ballStepsOfOpenMoveTarget Vp Λ kb (chartNormEqUntiltNormPow Vp Λ kb) (radiusNormPowEqVarpiOfAdmissible Vp Λ kb) (reductionCongModOfOpenMoveTarget Vp Λ kb))
    (existsLiftMoveOfMemBall_of_existsReduction Vp Λ kb (chartNormEqUntiltNormPow Vp Λ kb) (radiusNormPowEqVarpiOfAdmissible Vp Λ kb) (existsReduction Vp))
    (existsTorusMovesOfMoveRel Vp Λ kb (chartNormEqUntiltNormPow Vp Λ kb) (radiusNormPowEqVarpiOfAdmissible Vp Λ kb) (reductionUniqueOfSubsetCoords Vp))
    (fiberConnectedByOpenMoves_of_chartNormEq Vp Λ kb (chartNormEqUntiltNormPow Vp Λ kb) (radiusNormPowEqVarpiOfAdmissible Vp Λ kb) (reductionUniqueOfSubsetCoords Vp) (existsOpenMoveOfRadiusValue Vp)) hBR

theorem existsDictionaryOfTrivialMoveInput (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ExistsDictionaryOfTrivialMoveInput Vp Λ kb :=
  existsDictionaryOfTrivialMoveInput_of_existsDictRel Vp Λ kb (existsDictRelOfLocalRing Vp Λ kb hBR)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
