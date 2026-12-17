import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CentersOfLiftedAndTiltIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
universe u

theorem liftSncPrincipalIffTiltSncPrincipal_of_normalizedBlowupProperties (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hTR : TransferEveryBase p Λ kb) (hPr : HasPrincipalIffAtCorrespondingCentersForAllBases p Λ kb) (hN : NormalizedBlowupProperties Λ) : TiltIdealCorrespondence.LiftSncPrincipalIffTiltSncPrincipal p Λ kb :=
  liftSncPrincipalIffTiltSncPrincipal_of_existsCenters p Λ kb hTR hPr (existsCentersOfLiftedAndTiltIdeals_of_normalizedBlowupProperties p Λ kb hN)

theorem liftConstOnDiscIffTiltNormConst_of_normalizedBlowupProperties (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hT5 : UnitBallTransferEveryBase p Λ kb) (hTR : TransferEveryBase p Λ kb) (hN : NormalizedBlowupProperties Λ) (hCentersInNormBlowups : HasCentersInNormalizedBlowups p Λ kb)
    (hNL : HasSncPrincipalIffAtLiftCenters p Λ kb) : TiltIdealCorrespondence.LiftConstOnDiscIffTiltNormConst p Λ kb :=
  liftConstOnDiscIffTiltNormConst_of_existsCenters p Λ kb hT5 hTR (existsCentersOfLiftedAndTiltIdeals_of_normalizedBlowupProperties p Λ kb hN) hCentersInNormBlowups hNL

theorem normalizedBlowupProperties_of_hasWittBaseOver {p : ℕ} [Fact p.Prime] {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    (hD : ∃ (red : Λ →+* kb) (m : ℕ) (t : Fin m → Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HasWittBaseOver p red t) (hFN : FiniteNormalization Λ) : NormalizedBlowupProperties Λ := by
  obtain ⟨red, m, t, e, s, φ, hB⟩ := hD
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN

theorem liftSncPrincipalIffTiltSncPrincipal_of_hasWittBaseOver (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hTR : TransferEveryBase p Λ kb) (hPr : HasPrincipalIffAtCorrespondingCentersForAllBases p Λ kb) (hFN : FiniteNormalization Λ)
    (hD : ∃ (red : Λ →+* kb) (m : ℕ) (t : Fin m → Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HasWittBaseOver p red t) : TiltIdealCorrespondence.LiftSncPrincipalIffTiltSncPrincipal p Λ kb :=
  liftSncPrincipalIffTiltSncPrincipal_of_normalizedBlowupProperties p Λ kb hTR hPr (normalizedBlowupProperties_of_hasWittBaseOver hD hFN)

theorem liftConstOnDiscIffTiltNormConst_of_hasWittBaseOver (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hT5 : UnitBallTransferEveryBase p Λ kb) (hTR : TransferEveryBase p Λ kb) (hFN : FiniteNormalization Λ) (hCentersInNormBlowups : HasCentersInNormalizedBlowups p Λ kb)
    (hNL : HasSncPrincipalIffAtLiftCenters p Λ kb) (hD : ∃ (red : Λ →+* kb) (m : ℕ) (t : Fin m → Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.HasWittBaseOver p red t) :
    TiltIdealCorrespondence.LiftConstOnDiscIffTiltNormConst p Λ kb :=
  liftConstOnDiscIffTiltNormConst_of_normalizedBlowupProperties p Λ kb hT5 hTR (normalizedBlowupProperties_of_hasWittBaseOver hD hFN) hCentersInNormBlowups hNL

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
