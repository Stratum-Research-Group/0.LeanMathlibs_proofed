import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncConditionsOfBallTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.HomogeneousIdealsOfStableIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.SeeingIdealPowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltIdealCorrespondence
universe u

structure SncBallComparisons (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop where
  hMatchedTiltIdealOfStable : ExistsMatchedTiltIdealOfStable p Λ kb
  hSncPrincipalIffLift : SncPrincipalIffLiftSncPrincipal p Λ kb
  qc : ConstOnDiscIffLiftConstOnDisc p Λ kb
  canon : ExistsCanonicalLiftInBoundaryTube p Λ kb
  upPow : LiftIdealPowNormEq p Λ kb
  hatSnc : LiftSncPrincipalIffTiltSncPrincipal p Λ kb
  hatBall : LiftConstOnDiscIffTiltNormConst p Λ kb
  hTiltNormEqSncPrincipal : TiltNormEqAndSncPrincipalIff p Λ kb
  hTiltNormConstIffDominated : TiltNormConstIffDominated p Λ kb
  projIdealIsAdmissible : ProjIdealIsAdmissible p Λ kb
  overZ : ExistsTiltPointOverBoundaryTube p Λ kb
  normalized_blowup_one : NormalizedBlowupUnitIdealEq p Λ

structure DescentComparisons (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop where
  hExistsTiltIdealOfStable : ExistsTiltIdealOfStable p Λ kb
  hExistsBaseIdealOfTilt : ExistsBaseIdealOfTiltIdeal p Λ kb
  stConst : StableNormConstAlongMovesAt p Λ kb

section
variable {p : ℕ} [Fact p.Prime] {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
theorem SncBallComparisons.sncPrincipalIffCenterSncPrincipal (B : SncBallComparisons p Λ kb) : HasSncPrincipalIffTiltCenterSncPrincipal p Λ kb :=
  tiltSnc_of_sncPrincipalIffAdmissibleSnc p Λ kb (sncPrincipalIffAdmissibleSnc_of_modelToBall p Λ kb (modelToBall_of_norm_snc p Λ kb B.hMatchedTiltIdealOfStable (modelNorm_of_canonical p Λ kb B.hSncPrincipalIffLift B.canon B.upPow)
    (modelSnc_of_canonical p Λ kb B.hSncPrincipalIffLift B.canon B.hatSnc)) (ballToTilt_of_primeQuotientIdeal p Λ kb B.hTiltNormEqSncPrincipal B.projIdealIsAdmissible)) (existsUnder_of_pointOver p Λ kb B.overZ)
    (sncConditionIffOfNormPowEq_of_principalPow kb (normalizedBlowupEqOfNormPowEq kb) (isPrincipalPullbackIffOfNormPowEq kb))
theorem SncBallComparisons.constOnDiscIffDominated (B : SncBallComparisons p Λ kb) : ConstOnDiscIffDominated p Λ kb :=
  constOnDiscIffDominated_of_tiltBallIff p Λ kb (tiltBallIff_of_ballTransfer p Λ kb (ballTransfer_of_ballNorm p Λ kb B.hMatchedTiltIdealOfStable B.hTiltNormConstIffDominated (modelNorm_of_canonical p Λ kb B.hSncPrincipalIffLift B.canon B.upPow)
    (modelBall_of_canonical p Λ kb B.qc B.canon B.hatBall) B.hTiltNormEqSncPrincipal B.projIdealIsAdmissible) (existsUnder_of_pointOver p Λ kb B.overZ) (normalizedBlowupEqOfNormPowEq kb) (IdealNormDomination.seeIdealPowAt kb))
    (tiltAtOne p Λ kb) B.normalized_blowup_one
theorem DescentComparisons.existsTorusStableIdealOfStable (B : DescentComparisons p Λ kb) : ExistsTorusStableIdealOfStable p Λ kb :=
  existsTorusStableIdealOfStable_of_stableNormConst p Λ kb (existsHomogeneousIdealOfStableAt_of_tiltIdeal p Λ kb B.hExistsTiltIdealOfStable B.hExistsBaseIdealOfTilt) B.stConst
end

def HasReductionDatum (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∃ (red : Λ →+* kb) (m : ℕ) (t : Fin m → Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HasWittBaseOver p red t

theorem tiltSncPrincipalIff_of_sncBallComparisons (h : ∀ (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb],
    HasReductionDatum p Λ kb → SncBallComparisons p Λ kb) : TiltSncPrincipalIff.{u} :=
  fun p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ _ F eqv V Tv r₀ om hstd =>
    (h p Λ kb ⟨red, m, t, hstd.1⟩).sncPrincipalIffCenterSncPrincipal O Vp red t KV F eqv V Tv r₀ om hstd
theorem tiltConstOnBallIffDominated_of_sncBallComparisons (h : ∀ (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb],
    HasReductionDatum p Λ kb → SncBallComparisons p Λ kb) : TiltConstOnBallIffDominated.{u} :=
  fun p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ _ F eqv V Tv r₀ om hstd =>
    (h p Λ kb ⟨red, m, t, hstd.1⟩).constOnDiscIffDominated O Vp red t KV F eqv V Tv r₀ om hstd
theorem tiltStableIdealDescends_of_descentComparisons (h : ∀ (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb],
    HasReductionDatum p Λ kb → DescentComparisons p Λ kb) : TiltStableIdealDescends.{u} :=
  fun p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ _ F eqv V Tv r₀ om hstd =>
    (h p Λ kb ⟨red, m, t, hstd.1⟩).existsTorusStableIdealOfStable O Vp red t KV F eqv V Tv r₀ om hstd
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
