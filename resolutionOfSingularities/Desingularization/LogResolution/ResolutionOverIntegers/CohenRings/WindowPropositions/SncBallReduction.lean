import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.DescentComparisons
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CanonicalLiftInBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.AdmissibleProjectionIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoherenceOfLiftIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SymmetricMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltIdealCorrespondence
universe u

structure SncBallComparisonsAtBase (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : Prop where
  hMatchedTiltIdealOfStable : ExistsMatchedTiltIdealOfStable p Λ kb
  upIdl : LiftIdealIsCoherent p Λ kb
  hSncPrincipalIffLift : SncPrincipalIffLiftSncPrincipal p Λ kb
  qc : ConstOnDiscIffLiftConstOnDisc p Λ kb
  hatSnc : LiftSncPrincipalIffTiltSncPrincipal p Λ kb
  hatBall : LiftConstOnDiscIffTiltNormConst p Λ kb
  hTiltNormEqSncPrincipal : TiltNormEqAndSncPrincipalIff p Λ kb
  hTiltNormConstIffDominated : TiltNormConstIffDominated p Λ kb
  overZ : ExistsTiltPointOverBoundaryTube p Λ kb
  valuation_point : ValuativePointProperties Λ
  normalized_blowup : NormalizedBlowupProperties Λ
  base : ChartAxioms Λ
  normalized_blowup_variety : NormalizedBlowupIsVariety Λ
  openVar : OpenSubsetIsVariety Λ

theorem SncBallComparisonsAtBase.toSncBallComparisons {p : ℕ} [Fact p.Prime] {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (B : SncBallComparisonsAtBase p Λ kb) : SncBallComparisons p Λ kb :=
  ⟨B.hMatchedTiltIdealOfStable, B.hSncPrincipalIffLift, B.qc, CanonicalLift.existsCanonicalLiftInBoundaryTube p Λ kb, liftIdealPowNormEq_of_liftIdealIsCoherent p Λ kb B.upIdl B.valuation_point, B.hatSnc, B.hatBall, B.hTiltNormEqSncPrincipal, B.hTiltNormConstIffDominated,
    projIdealIsAdmissible p Λ kb, B.overZ, IdealNormDomination.normalizedBlowupOneOfVariety_of_base p Λ B.normalized_blowup B.base B.normalized_blowup_variety B.openVar⟩

theorem descentComparisons_of_existsTiltIdealOfStable {p : ℕ} [Fact p.Prime] {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hB : ExistsTiltIdealOfStable p Λ kb) (hQ : ExistsBaseIdealOfTiltIdeal p Λ kb) (hC : StableNormConstAlongMoves.{u}) : DescentComparisons p Λ kb :=
  ⟨hB, hQ, tiltLocalCondition_of_forall hC p Λ kb⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
