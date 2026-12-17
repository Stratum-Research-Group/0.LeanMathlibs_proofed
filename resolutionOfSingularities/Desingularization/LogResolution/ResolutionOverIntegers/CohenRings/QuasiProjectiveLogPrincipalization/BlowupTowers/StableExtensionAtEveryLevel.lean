import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CenteredMonomialBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PrincipalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb mt : ℕ} (sb : Fin eb → k) (tb : Fin mt → k) (φ : k →+* k)

def SeenMonomiallyOfCommonOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ)
  (F : EquivariantBoundaryVariety k K j) (s I r : IdealSheaf k K) (U : PointSpace k K) (w : LocalSeminorm k K), (∀ R ∈ F.X, IsPrincipalAt F.π R) → BoundaryContainsParameters F tb →
  F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X I → F.IsAdmissibleIdeal F.X r → IsOpenSubspace U (normalizedBlowup F.X I) → IsOpenSubspace U (normalizedBlowup F.X r) →
  (∀ R ∈ U, IsLogRegular (pullback F.X F.π) R) → w ∈ F.tube F.X → (∃ R ∈ U, w.IsCentredAt R) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F s I w → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt F s r w

theorem hasStableExtensionAtEveryLevel_of_extendsToStable (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable k) : StableExtensionAtLevel.HasStableExtensionAtEveryLevel k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T _ hGV hOK i
  have : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  obtain ⟨-, -, hCy, hcard, -⟩ := hGV
  intro hAC _ hBig U W hW hUW hne hinv _ heqv
  obtain ⟨I, hI, rfl⟩ := hW
  obtain ⟨r, hr, hro⟩ := hE K (T.Kf i) p O V κ red eb mt sb tb φ hBR hAC hCy hcard.2 (BaseBoundaryVariety.baseInvertibleBoundaryVariety hOK) B.N i (T.X' i)
    ⟨B.N_pos, B.snc⟩ hBig I U hI hUW hne hinv heqv
  exact ⟨r, ⟨hr.1, hr.2⟩, hro⟩

theorem hasStableStepAtEveryLevel (hFN : FiniteNormalization k) (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase k tb) (hGO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularLocusOpen k tb)
    (hLC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase k tb) (hSeenMonomially : SeenMonomiallyOfCommonOpen k tb) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantOpenExtendsToStable k)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnBlowup k) (hBb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) : StableExtensionAtLevel.HasStableStepAtEveryLevel k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T _ hGV hOK i
  have := hBR.isDomain
  have := hBR.noeth
  have := hBR.charZero
  have : Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k) := ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite k hBR hFN⟩
  have : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR
  have hsc := BaseBoundaryVariety.boundaryContainsParameters_frameOverBase hb hOK.2.1 (T.X' i)
  have hπ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.isPrincipalAt_boundaryIdeal_frameOverBase hb (fun R hR => (B.snc R hR).2) (T.X' i)
  obtain ⟨-, -, hCy, hcard, -⟩ := hGV
  intro hAC _ hBig s J hs hJ
  obtain ⟨s', m, hs', hm1, hm2, hm3, hUo, hsnc, hpr, htop, hlast⟩ :=
    CenteredMonomialBlowup.exists_monomialBlowup_isStrictNormalCrossings_centered hTP hGO hLC (T.X' i).F hsc hπ hs.1 hJ.1
  obtain ⟨hinv, heqv⟩ := StableExtensionAtLevel.isEquivariant_normalizedBlowup_blowupLogRegularLocus hGO hA hBb hBR hAC hCy hOK hs.2 hm1 hm2 hm3
  obtain ⟨r, hr, hro⟩ := hE K (T.Kf i) p O V κ red eb mt sb tb φ hBR hAC hCy hcard.2 (BaseBoundaryVariety.baseInvertibleBoundaryVariety hOK) B.N i (T.X' i)
    ⟨B.N_pos, B.snc⟩ hBig s' _ hs' hUo ⟨_, htop⟩ hinv heqv
  refine ⟨r, m, ⟨hr.1, hr.2⟩, hm1, hm2, hm3, hro, hsnc, hpr, ?_⟩
  rintro w hw hc
  obtain ⟨h1, hcU, h3⟩ := hlast w hw hc
  refine ⟨?_, h3 r hr.1 hro.1⟩
  obtain ⟨R, hR, hG, hcR, T', hT'⟩ := h1
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LevelConditions.isDominatedByMonomials_of_isSeenMonomiallyAt (hSeenMonomially (T.Kf i) i (T.X' i).F s s' r _ w hπ hsc hs.1 hs' hr.1
    hUo hro heqv.1 hw.1 hcU ⟨R, ⟨hR, hG⟩, hcR, T', hT'⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
