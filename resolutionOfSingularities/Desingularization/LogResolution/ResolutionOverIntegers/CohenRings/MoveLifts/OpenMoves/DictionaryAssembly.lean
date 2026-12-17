import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.LocalRingDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.UntiltPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.TubePointsMapToPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DictionaryInputTrivialMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation MonicPolynomialsHaveRoots UntiltFieldIsValued)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]

theorem existsDictRelOfLocalRing_of_ballConditions (hS : MemBallOfLiesOverSamePoint Vp Λ kb) (hA : BallStepsOfOpenMoveSource Vp Λ kb) (hBf : BallStepsOfOpenMoveTarget Vp Λ kb) (hBall : ExistsLiftMoveOfMemBall Vp Λ kb)
    (hOm : ExistsTorusMovesOfMoveRel Vp Λ kb) (hF : FiberConnectedByOpenAndTorusMoves Vp Λ kb) (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) : ExistsDictRelOfLocalRing Vp Λ kb := by
  intro red mt tl KV _ _ _ j F V Tv r₀ om I ⟨e, s, φ, hB⟩ hAC hr hOC
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase
  refine ⟨{ lies := I.LiesOver, tball := InUntiltNormBall Vp F V Tv, om := fun P P' => om P.1 P'.1, omY := I.OpenMove, torY := I.TorusMove,
            fwd := ?_, conv_ball := hBall red tl F V Tv r₀ om I hAC hCy hBR hr,
            conv_om := hOm red tl F V Tv r₀ om I hAC hCy hr hOC,
            same_under := hS red tl F V Tv r₀ om I hAC hCy hr,
            ex_under := LiesUnder.exists_untiltPoint_lies hB I hAC hCy
              (tubePoint_mapsTo_point_of_isNoetherianRing Vp Λ kb (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (valuativePointProperties_of_frobeniusLiftBase hB) red tl F V Tv r₀ om I hAC),
            ex_over := I.exOver }, rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, rfl, rfl,
    hF red tl F V Tv r₀ om I hAC hCy hr⟩
  rintro z z' P P' hz ⟨i, q, hq | hq, hmv⟩ hz'
  · exact hA red tl F V Tv r₀ om I hAC hCy hr z z' P P' i q hq hmv hz hz'
  · exact hBf red tl F V Tv r₀ om I hAC hCy hr z z' P P' i q hq hmv hz hz'

theorem existsDictionaryOfTrivialMoveInput_of_existsDictRel (h : ExistsDictRelOfLocalRing Vp Λ kb) : ExistsDictionaryOfTrivialMoveInput Vp Λ kb :=
  fun red _ t _ _ _ _ _ F V Tv r₀ I hR hP _ _ hr =>
    h red t F V Tv r₀ _ I hR hP.2.2.2.2.2.2 hr fun _ _ h => h.elim
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
