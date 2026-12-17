import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowDictionaryOfTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WittBaseOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumConstantAlongOpenMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FFiniteCharPos κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem windowDataExistsOfFrameOverBaseChain_of_existsTiltFrame (hEx : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), ExistsTiltFrameWithMonomialPullbackOverBase Vp Λ κ)
    (hPts : TiltSeminormPointsCover.{u}) (hFl : TiltStableIdealLifts.{u}) (hMono : TiltMonomialIdealLiftsPrincipalOfRefinedTilt.{u}) (hDown : TiltStableIdealDescends.{u}) (hLift : TiltSupremumLifts.{u})
    (hGs : TiltGaussPointNormLe.{u}) (hSnc : TiltSncPrincipalIff.{u}) (hBall : TiltConstOnBallIffDominated.{u})
    (hSupEqIdealNorm : HasSupremumEqIdealNormOnMoveClosedSet Λ p κ red s t φ) (hSG : HasUntiltIdealNormLeSupremum Λ p κ red s t φ) (hCen : HasUntiltCenterOfBlowupPoint Λ p κ red s t φ) (hOff : BlowupOffBoundaryIsSncPrincipal Λ)
    (hSupConstOnClosedBall : HasSupremumConstantOnClosedBall Λ p κ red s t φ) (hTM : SupTConstAlongOpenMovesOfLevel Λ p κ red s t φ) (hQ : HasSupremumPowOfHomogeneousIdealNorm Λ p κ red s t φ) :
    WindowDataExistsOfFrameOverBaseChain Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N l X' O _ _ _ Vp hPrem hSC hBig hAC V T r₀ hW hZ
  have hS : TiltStandingHypotheses Vp red X'.F (fun V => IsEquivariant Vp t (some N) X' V) V T r₀
      (fun P Q : UntiltPoint Vp Λ K' t => IsMove (some N) X' P Q true) (fun P Q : UntiltPoint Vp Λ K' t => IsMove (some N) X' P Q true) :=
    ⟨WittBaseHypotheses.hasWittBaseOver_of_frobeniusLiftBase hB, hSC, hPrem.2.2.2, X'.pEq.trans F₀.pe, hPrem.2.2.1, hBig, hAC, hW, hZ, fun _ _ h => h,
      fun _ hJ P hP Q hQ hPQ => hJ.2.2.2 P hP Q ⟨Or.inl hPQ, hQ⟩⟩
  have hV := windowPremises_of_tiltStandingHypotheses hS
  obtain ⟨yy⟩ := hEx O Vp red t F₀ X' V T r₀ N (WittBaseHypotheses.hasWittBaseOver_of_frobeniusLiftBase hB) hPrem hSC hBig hAC hW hZ
  refine ⟨⟨fun _ _ _ h => h.2, fun I hI P hP => ⟨fun Q hPQ => ?_, fun Q hPQ => ?_⟩, fun I hI => ?_⟩,
    nonempty_windowDictionaryData_of_monomialPullback hB hS yy hPts hFl hMono hDown hLift hGs hSnc hBall hSupEqIdealNorm hSG hCen hOff⟩
  · exact hTM hB K K' F₀ N l X' O Vp hPrem hSC hBig hAC V T r₀ hW I hI P hP Q hPQ
  · exact hSupConstOnClosedBall hB K' Vp X'.F _ V T r₀ hV hW I hI.1 hI.2.2.1 P hP Q hPQ
  · exact hQ hB K' Vp X'.F _ V T r₀ hV hW hZ I hI.1 hI.2.1 hI.2.2.1

theorem windowDataExistsOfTorusFrame_of_existsTiltFrame (hEx : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), ExistsTiltFrameWithMonomialPullbackTrivialMoves Vp Λ κ)
    (hPts : TiltSeminormPointsCover.{u}) (hFl : TiltStableIdealLifts.{u}) (hMono : TiltMonomialIdealLiftsPrincipalOfRefinedTilt.{u}) (hDown : TiltStableIdealDescends.{u}) (hLift : TiltSupremumLifts.{u})
    (hGs : TiltGaussPointNormLe.{u}) (hSnc : TiltSncPrincipalIff.{u}) (hBall : TiltConstOnBallIffDominated.{u})
    (hSupEqIdealNorm : HasSupremumEqIdealNormOnMoveClosedSet Λ p κ red s t φ) (hSG : HasUntiltIdealNormLeSupremum Λ p κ red s t φ) (hCen : HasUntiltCenterOfBlowupPoint Λ p κ red s t φ) (hOff : BlowupOffBoundaryIsSncPrincipal Λ)
    (hSupConstOnClosedBall : HasSupremumConstantOnClosedBall Λ p κ red s t φ) (hQ : HasSupremumPowOfHomogeneousIdealNorm Λ p κ red s t φ) : WindowDataExistsOfTorusFrame Λ p κ red s t φ := by
  intro hB K _ _ _ j F O _ _ _ Vp hSemi hCy hRB hBig hAC V T r₀ hW hZ
  have hS : TiltStandingHypotheses Vp red F.toEquivariantBoundaryVariety (fun _ => True) V T r₀ (fun _ _ : UntiltPoint Vp Λ K t => False)
      (fun _ _ : UntiltPoint Vp Λ K t => False) :=
    ⟨WittBaseHypotheses.hasWittBaseOver_of_frobeniusLiftBase hB, F.algebraMap_mem_boundaryIdeal, ⟨hCy, hRB⟩, F.pe, hSemi, hBig, hAC, hW, hZ, fun _ _ h => h, fun _ _ _ _ _ _ h => h.elim⟩
  have hV := windowPremises_of_tiltStandingHypotheses hS
  obtain ⟨yy⟩ := hEx O Vp red t F.toEquivariantBoundaryVariety V T r₀ (WittBaseHypotheses.hasWittBaseOver_of_frobeniusLiftBase hB) hV hW hZ
  refine ⟨⟨fun _ _ _ h => h.2, fun I hI P hP => ⟨fun _ h => h.elim, fun Q hPQ => ?_⟩, fun I hI => ?_⟩,
    nonempty_windowDictionaryData_of_monomialPullback hB hS yy hPts hFl hMono hDown hLift hGs hSnc hBall hSupEqIdealNorm hSG hCen hOff⟩
  · exact hSupConstOnClosedBall hB K Vp F.toEquivariantBoundaryVariety _ V T r₀ hV hW I hI.1 hI.2.2 P hP Q hPQ
  · exact hQ hB K Vp F.toEquivariantBoundaryVariety _ V T r₀ hV hW hZ I hI.1 hI.2.1 hI.2.2
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
