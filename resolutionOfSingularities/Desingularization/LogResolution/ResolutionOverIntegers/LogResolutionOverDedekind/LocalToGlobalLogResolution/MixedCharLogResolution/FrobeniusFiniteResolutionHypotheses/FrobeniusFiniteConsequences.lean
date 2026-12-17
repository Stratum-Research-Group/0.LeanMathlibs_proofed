import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.EmbeddedResolutionOverPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MixedCharResolutionOfToricHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BallVanishingReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.WindowWithoutLevelIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WeightIdealNormAlongMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitAdaptedNaturalChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharPResolutionHypotheses.ResolutionHypothesesCharP
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LogPrincipalizationNearBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FrobeniusFiniteReduction
open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

theorem mixedCharResolutionChartAndWindowHypotheses_of_frobeniusFinite (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] : MixedCharResolutionChartAndWindowHypotheses p κ where
  tChartCrit := fun Λ _ _ _ _ _ _ _ _ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartCriterionOfFG_of_isLocalRing Λ
  frobeniusLiftBaseProperty := fun Λ _ _ _ _ _ _ _ _ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.weightIdealNormConstantAlongMoves_forall Λ
    (fun p _ κ _ _ red _ _ s t φ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitAdaptedCoordinates.existsOrbitAdaptedNaturalChart Λ p κ red s t φ)
  windowW := fun Λ _ _ red _ _ s t φ _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.windowPropositionWithoutLevelIdeals Λ p κ red s t φ

theorem mixedCharResolutionHypotheses_of_frobeniusFinite (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] :
    MixedCharResolutionHypotheses p κ :=
  ToricHypotheses.mixedCharResolutionHypotheses_of_toricHypotheses p κ (BallVanishingHypotheses.mixedCharResolutionToricHypotheses_of_withoutWindow p κ (mixedCharResolutionChartAndWindowHypotheses_of_frobeniusFinite p κ))

theorem quasiProjectiveLogPrincipalization_of_frobeniusFinite (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
    (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    QuasiProjectiveLogPrincipalization Λ p κ red s t φ :=
  quasiProjectiveLogPrincipalization_of_hasStructureNearEveryPoint Λ p κ red s t φ (quasiProjectiveHasStructure_of_resolutionHypotheses p κ (RelativeResolutionHypotheses.resolutionHypothesesOfCharP p κ) (mixedCharResolutionHypotheses_of_frobeniusFinite p κ) Λ red s t φ)
    (logPrincipalizationNearBoundary_of_resolutionHypotheses p κ (RelativeResolutionHypotheses.resolutionHypothesesOfCharP p κ) (mixedCharResolutionHypotheses_of_frobeniusFinite p κ) Λ red s t φ)

theorem germAxioms_and_normSphereGermProperties_of_frobeniusLiftBase (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
    (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    PrincipalBoundaryGermConditions Λ p κ red s t φ ∧ NormSphereGermGlues Λ p κ red s t φ ∧ NormSphereGermHasLeaflessFamilyExtension Λ p κ red s t φ ∧ NormSphereGermHasJoinAtBase Λ p κ red s t φ := by
  have hI3 := BallVanishingHypotheses.mixedCharResolutionToricHypotheses_of_withoutWindow p κ (mixedCharResolutionChartAndWindowHypotheses_of_frobeniusFinite p κ)
  have hI := ToricHypotheses.mixedCharResolutionHypotheses_of_toricHypotheses p κ hI3
  have hR := RelativeResolutionHypotheses.resolutionHypothesesOfCharP p κ
  have hFN : FiniteNormalization Λ := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hB2' := hI.b2 Λ red e m s t φ hB
  have hB0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.blowupFoundationsAndToricResolution_of_finiteNormalization hB hFN (hI.b0 Λ red e m s t φ hB)
  have hT := hI.toric Λ red e m s t φ hB
  have hOf := seminormPointLiftsToUntiltPoint_of_frobeniusLiftBase Λ p κ red s t φ hB
  have hNF : NormalizationFinite Λ := FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN
  have hW := hI.windowW Λ red e m s t φ hR
  have hTW := hI.windowTW Λ red e m s t φ hR
  have hToricChartExists := ToricHypotheses.toricChartExists_of_toricHypotheses Λ p κ red s t φ hI3 hB
  have hTM := LogPrincipalizationNearBoundary.toricChartMonomialProperties Λ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}
  have hTG := LogPrincipalizationNearBoundary.toricChartGaussNormSupermultiplicative Λ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}
  have hTor := ToricHypotheses.radiusTorsorBlowupIsLogRegular_of_toricHypotheses Λ p κ red s t φ hI3 hB
  have hZ := LogPrincipalizationNearBoundary.existsZariskiChartAt Λ (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatPAdicLiftExists p) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LocalTiltPresentation.localTiltExists Λ)
      (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisOfRegularLocalRing p) (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.pBasisSpreadsOut p)
  have hLL := LogPrincipalizationNearBoundary.existsLogLiftAtBoundaryPoint Λ
  have hRS := LogPrincipalizationNearBoundary.existsLiftNearOfMemBallOfSeparated Λ
  have hSeenMonomially := LogPrincipalizationNearBoundary.seenMonomiallyOfCommonOpen_of_toricClosingProperties Λ p κ red s t φ hB hFN hT
  have hFB := hI3.fillB Λ red e m s t φ
  obtain ⟨hB2, _hEXT, hEQ, hOC, hFrobeniusFinite, hGX, hGB, hSB⟩ := hB2'
  obtain ⟨_hG1, _hG2, _hG4, _hST, _hSTp, hLa, hLd, hD3, hES, hA, hD2, _hGam⟩ := hB2
  have hPX : NormSphereGermHasLeaflessFamilyExtension Λ p κ red s t φ := LogPrincipalizationNearBoundary.normSphereGermHasLeaflessFamilyExtension_of_toric Λ p κ red s t φ hFN hB0 hT hOf hEQ hD3 hTW hTor hZ hLL hRS
  have hPB : BaseGermHasFamilyExtension Λ p κ red s t φ :=
    LogPrincipalizationNearBoundary.baseGermHasFamilyExtension_of_toricClosingProperties Λ p κ red s t φ hFN hB0 hT hLa hA hFrobeniusFinite hES hD2 hEQ hD3 hW hTor hSeenMonomially hZ hLL hRS
  have hEm : BaseGermEventuallyEmpty Λ p κ red s t φ := by
    have := hB.isNoetherianRing_of_frobeniusLiftBase; have := hB.isDomain; have := hB.charZero; have : Fact (NormalizationFinite Λ) := ⟨hNF⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.exists_empty_germ Λ p
  have hSLX : LocalSncPrincipalization.UniformLocalSncPrincipalization Λ p κ red s t φ := LocalSncPrincipalization.localStepOnAllFrames_of_toric Λ p κ red s t φ hNF hT
  have hJ00 : BaseGermJoinsAtLevelZero Λ p κ red s t φ := PrincipalBoundaryReduction.baseGermJoinsAtLevelZero_of_baseGermFills Λ p κ red s t φ hGB hSB hEm hPB hFB
  have hGP : ExistsPointRealizingMonomialBound Λ t := existsPointRealizingMonomialBound_of_frobeniusLiftBase hB hFN hToricChartExists hTM hTG
  have hGermAxiomsPrincipalBdry : PrincipalBoundaryGermConditions Λ p κ red s t φ := PrincipalBoundaryGermAxioms.principalBoundaryGermConditions_of_exists_point Λ p κ red s t φ hGP hT.psTransGen
  have hBaseGermAxiomsHold : BaseGermConditions Λ p κ red s t φ := GoodBallPointGermAxioms.germAxioms_of_goodBallPoint Λ p κ red s t φ hT.isLogRegular_cube hT.psTransGen hGP
  have hExistsCubeTower : ExistsCubeTower Λ p t := CubeTower.existsCubeTower_of_overCube hB hFN hOC
  have hNormSphereJoinAtBase : NormSphereGermHasJoinAtBase Λ p κ red s t φ :=
    (LocalSncPrincipalization.joinDominatesOfJoinAtOrigin_of_normalizationFinite hNF (NormalizedBlowupQuasiProjective.normalizedBlowupPreservesQuasiProjective_of_frobeniusLiftBase hNF hB) hLd hSLX hGX) hB hExistsCubeTower hBaseGermAxiomsHold
      (GoodModelExistence.goodPerfectValuationExistsOfAdmissible Λ p κ red s t φ) hJ00
  exact ⟨hGermAxiomsPrincipalBdry, hGX, hPX, hNormSphereJoinAtBase⟩

theorem toricClosingProperties_of_frobeniusLiftBase (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
    (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hB : FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t :=
  (mixedCharResolutionHypotheses_of_frobeniusFinite p κ).toric Λ red e m s t φ hB

theorem gaussPointStabilityAndGluingProperties_of_frobeniusLiftBase (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
    (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hB : FrobeniusLiftBase Λ p κ red s t φ) : GaussPointStabilityAndGluingProperties Λ p κ red s t φ :=
  (mixedCharResolutionHypotheses_of_frobeniusFinite p κ).b2 Λ red e m s t φ hB

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FrobeniusFiniteReduction
