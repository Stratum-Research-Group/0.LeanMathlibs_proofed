import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.BallRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowDataOfTiltFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

structure TorusFrameSupremumInputs : Prop where
  existsTrivialMovesFrame : letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), ExistsTiltFrameWithMonomialPullbackTrivialMoves Vp Λ κ
  pts : TiltSeminormPointsCover.{u}
  fl : TiltStableIdealLifts.{u}
  flMono : TiltMonomialIdealLiftsPrincipalOfRefinedTilt.{u}
  down : TiltStableIdealDescends.{u}
  lift : TiltSupremumLifts.{u}
  gaussLe : TiltGaussPointNormLe.{u}
  snc : TiltSncPrincipalIff.{u}
  ball : TiltConstOnBallIffDominated.{u}
  supEqIdealNormOnMoveClosedSet : HasSupremumEqIdealNormOnMoveClosedSet Λ p κ red s t φ
  supGe : HasUntiltIdealNormLeSupremum Λ p κ red s t φ
  cen : HasUntiltCenterOfBlowupPoint Λ p κ red s t φ
  offZ : BlowupOffBoundaryIsSncPrincipal Λ
  supTBall : HasSupremumConstantOnClosedBall Λ p κ red s t φ
  hSupPowHomogeneousIdealNorm : HasSupremumPowOfHomogeneousIdealNorm Λ p κ red s t φ

structure OverFrameSupremumInputs : Prop extends TorusFrameSupremumInputs Λ p κ red s t φ where
  existsOverBaseFrame : letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), ExistsTiltFrameWithMonomialPullbackOverBase Vp Λ κ
  supTMove : SupTConstAlongOpenMovesOfLevel Λ p κ red s t φ

theorem windowDataExistsOfTorusFrame_of_supremumInputs (L : TorusFrameSupremumInputs Λ p κ red s t φ) : WindowDataExistsOfTorusFrame Λ p κ red s t φ :=
  letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
  windowDataExistsOfTorusFrame_of_existsTiltFrame Λ p κ red s t φ L.existsTrivialMovesFrame L.pts L.fl L.flMono L.down L.lift L.gaussLe L.snc L.ball L.supEqIdealNormOnMoveClosedSet L.supGe L.cen
    L.offZ L.supTBall L.hSupPowHomogeneousIdealNorm

theorem windowDataExistsOfFrameOverBaseChain_of_supremumInputs (L : OverFrameSupremumInputs Λ p κ red s t φ) : WindowDataExistsOfFrameOverBaseChain Λ p κ red s t φ :=
  letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
  windowDataExistsOfFrameOverBaseChain_of_existsTiltFrame Λ p κ red s t φ L.existsOverBaseFrame L.pts L.fl L.flMono L.down L.lift L.gaussLe L.snc L.ball L.supEqIdealNormOnMoveClosedSet L.supGe
    L.cen L.offZ L.supTBall L.supTMove L.hSupPowHomogeneousIdealNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
