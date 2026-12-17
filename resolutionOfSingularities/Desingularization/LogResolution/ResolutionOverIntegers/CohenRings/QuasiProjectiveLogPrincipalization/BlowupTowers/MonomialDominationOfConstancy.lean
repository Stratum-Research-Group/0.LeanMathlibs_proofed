import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ConstancyOfMonomialDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DominationByMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor dominatingPart)
universe u

theorem dominatedByMonomialsOfConstOnUnitBallOfPrincipalBoundary {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e mt : ℕ} {sb : Fin e → Λ} {t : Fin mt → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red sb t φ)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots Vp) (hBoundedSeminormsArePullbacks : BoundedSeminormsArePullbacks Vp κ)
    (hM2 : MonomialNormOnUnitBall.MonomialNormLeSupOnUnitBall Λ p κ red sb t φ) : TorusFrameHypotheses.DominatedByMonomialsOfConstOnUnitBallOfPrincipalBoundary Λ Vp t := by
  intro K _ _ _ j F hp hsc hpi sI J V w P hs hJ hVo hsnc _hw hwR0 hPw hPZ hC
  obtain ⟨R, hRV, hwR⟩ := hwR0
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hX := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction.exists_chart_of_isNormalVariety F.var
  have hsepX : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SeparatedCenters.IsSeparated F.X := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SeparatedCenters.isSeparated_of_subset_isNormalVariety F.var subset_rfl
  have hJsub : ∀ R ∈ F.X, J R ⊆ R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover F.X J hJ.1 hX
  have hPR : IsCenter P R :=
    ⟨by rw [← hPw.1]; exact hwR.1, fun f hf => by rw [← hPw.2 f]; exact hwR.2 f hf⟩
  obtain ⟨T, hTm, hJT, hTle⟩ :=
    hM2 hB O Vp hAC hBoundedSeminormsArePullbacks K j ⟨F, hp, hsc, hpi⟩ (normalizedBlowup F.X sI) V J P R ⟨sI, hs, rfl⟩ hVo hsnc hJ hPZ hRV hPR
  have hVX : ∀ R ∈ V, ∃ R0 ∈ F.X, Dominates R R0 := by
    intro R hR
    obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hVo.1 hR
    exact ⟨R0, hR0, hd⟩
  have hgood : IsLogRegular (pullback F.X F.π) R := by
    obtain ⟨C, -⟩ := (hsnc R hRV).1
    exact ⟨C⟩
  refine ⟨R, hVo.1 hRV, hgood, hwR, T, hTm, hJT, fun m hm => ?_⟩
  have hsup : sSup {x | ∃ Q, InUnitBall (frameBoundaryIdeal F) V P Q ∧ x = untiltIdealNorm V (pullback F.X J) Q} ≤
      untiltIdealNorm V (pullback F.X J) P := by
    refine Real.sSup_le ?_ (MonomialNormOnUnitBall.untiltIdealNorm_nonneg V (pullback F.X J) P)
    rintro x ⟨Q, hQ, rfl⟩
    exact (hC Q hQ).le
  rw [hPw.2 m, ← PointShadow.untiltIdealNorm_eq_idealNorm hPw,
    ← MonomialNormOnUnitBall.untiltIdealNorm_pullback hCy hsepX hJsub hVX P ⟨R, hRV, hPR⟩]
  exact (hTle m hm).trans hsup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
