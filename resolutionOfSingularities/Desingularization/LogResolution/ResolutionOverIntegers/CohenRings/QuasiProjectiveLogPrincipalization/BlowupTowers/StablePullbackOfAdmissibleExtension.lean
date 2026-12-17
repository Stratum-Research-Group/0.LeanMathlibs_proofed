import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorIntegrality
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace PullToExtensionStability
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Classical

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PullToExtensionStability.stablePullbackToRadiusTorsor_of_pullToExtensionIsAdmissible (hPQ : TorusFrameHypotheses.PullToExtensionIsAdmissible k) : BaseBoundaryVariety.StablePullbackToRadiusTorsor k p κ red sb tb φ := by
  intro hR K _ _ _ O _ _ _ V B T hAx hV hB i r₀ D J hJ
  have := hasBoundaryVariety_of_frobeniusLiftBase hR
  have := BaseGermAxioms.faithfulSMul_field T i
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hCy : UntiltFieldIsValued V := hV.2.2.1
  have hPr := BaseGermAxioms.isPrincipalAt_boundaryIdeal T i
  have hRadiusTorsor := D.rad
  have hr : 0 < r₀ := radius_pos_of_isRadiusTorsorVariable hRadiusTorsor
  have hq := (hPQ (T.Kf i) D.K₂ i (T.X' i).F D.X2.F D.Tt r₀ J hRadiusTorsor hPr hr (DescentDomains.idealCondition_of_stableOnTower hJ)).1
  refine ⟨hq, hq.1, hq.2.1, hq.2.2, ?_⟩
  intro P hP Q hm
  obtain ⟨hP1, hQ1, hball, htilt⟩ := hm
  have hcP := hP1.2.2.1
  have hcQ := hQ1.2.2.1
  show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X (pullToExtension (T.X' i).F.X J) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X (pullToExtension (T.X' i).F.X J) P
  rw [untiltIdealNorm_pullToExtension_eq_restrict hCy hRadiusTorsor hr hPr hJ.1 Q hcQ, untiltIdealNorm_pullToExtension_eq_restrict hCy hRadiusTorsor hr hPr hJ.1 P hcP]
  refine hJ.2.2.2 _ (restrict_mem_untiltTube hCy hRadiusTorsor hr hPr P hP) _
    ⟨restrict_mem_untiltTube hCy hRadiusTorsor hr hPr P hP1, restrict_mem_untiltTube hCy hRadiusTorsor hr hPr Q hQ1, ?_, ?_⟩
  · have hb := GermAxiomClauses.restrict_mem_ball (K₁ := T.Kf i) hball
    rw [untiltIdealNorm_boundaryIdeal_eq_restrict hCy hRadiusTorsor hr hPr P hcP] at hb
    exact hb
  · intro l
    obtain ⟨vb, c, h1, h2, h3⟩ := htilt l.castSucc
    rw [D.v_cast] at h1 h2
    exact ⟨vb, c, GermAxiomClauses.isTiltAt_restrict h1, GermAxiomClauses.isTiltAt_restrict h2, h3⟩
end

end PullToExtensionStability
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
