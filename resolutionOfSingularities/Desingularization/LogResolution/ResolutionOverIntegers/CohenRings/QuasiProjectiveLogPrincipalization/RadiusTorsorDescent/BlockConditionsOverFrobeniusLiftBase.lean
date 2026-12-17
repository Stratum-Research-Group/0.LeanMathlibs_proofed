import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.EquivariantFillingHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorCondition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.FrameEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableBump
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.NormalizationFiniteness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem fillingHypotheses_of_frobeniusLiftBase (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (h2 : GaussPointStabilityAndGluingProperties Λ p κ red s t φ) (h0 : BlowupFoundationsAndToricResolution Λ t)
    (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricClosingProperties Λ t) (hNF : NormalizationFinite Λ) (hW : WindowPropositionWithoutLevelIdeals Λ p κ red s t φ)
    (hPB : BaseGermHasFamilyExtension Λ p κ red s t φ) (hD2n : TorusQuotientNormalizedBlowupIsLogRegular Λ p κ red s t φ) : FillingHypotheses Λ p κ red s t φ := by
  haveI := hB.isDomain
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase
  obtain ⟨⟨hGaussPointExistsUnique, hGP2, hGaussPointPreservesMonomialNorms, hST, hSTp, hEquivOfStableOnBlowup, -, hD3, hExt, hA, hD2, hGam⟩, hMonomialExt, hEQ, -, hEquivClosedUnderBlowup, -, hGlB, hSlB⟩ := h2
  obtain ⟨hb, hgr, hv, hI, hN, -, -, hk, hni, hTubeCont, -, hp, hm, -⟩ := h0
  have hN2 : NormalizedBlowupCalculus Λ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupCalculus_of_normalizedBlowupProperties (k := Λ) hb hv hI (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.integralClosureProperties Λ hB) hN hp
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusTorsorOverSncDomain_of_radiusTorsorIsLogRegular Λ p κ red s t φ hb hgr hv hm hk hNF hni hI hN hT.radiusTorsorOfIdeals_isLogRegular
  have hL := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.existsLiftToRadiusTorsor_of_radiusTorsorIsLogRegular Λ p κ red s t φ hb hgr hv hm hk hNF hni hI hN hp hT.radiusTorsorOfIdeals_isLogRegular
  have hA' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.isEquivariantOfStableOnEquivariantBlowup_of_openMoves Λ hA
  have hEq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump.baseIsEquivariant_of_isEquivariantOfStableOnBlowup Λ hEquivOfStableOnBlowup hN hb hgr hv (fun _ t' => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t') hp
  exact
    { glue := hGlB, slice := hSlB, pfam := hPB, extStable := hExt, isEquivariantOfStableOnBlowup := hEquivOfStableOnBlowup, equivClosedUnderMonomialBlowup := hEquivClosedUnderBlowup, equivariantOfStableEquivBlowup := hA',
      ext := hMonomialExt, existsSncBlowupsDominatedPts := hEQ, d2 := hD2, torsorBlowupDescends := hD3, existsUniqueGaussPoint := hGaussPointExistsUnique, gaussPointHomogeneousValuation := hGP2, gaussPointPreservesNorms := hGaussPointPreservesMonomialNorms, existsStableIdealOfSupNorm := hST,
      principalAtCenterOfStableIdeal := hSTp, levelClassesCompact := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump.levelClassesCompact_of_baseIsEquivariant Λ hTubeCont hb hgr hv hm hST hGaussPointExistsUnique hGaussPointPreservesMonomialNorms hEq,
      gamResZ := hGam, window := hW, torsor_equality_trivial := hD2n,
      initialTorsorCondition := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.torsorCondition_of_passesToRadiusTorsor Λ p κ red s t φ hb hv hI hN hN2 hp hm hT.exists_monomial_admissibleIdeal
        (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToRadiusTorsor_of_normalizationFinite Λ hNF) hD hL,
      radiusTorsor_isChainDomain := hD, equivariant_normSphere := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.equivariancePreservedOnFrames_of_modelsAndLogBlowups Λ p κ red s t φ hA' hEquivClosedUnderBlowup }

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
