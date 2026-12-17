import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SupNormIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase boundaryTube)
universe u
variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint.supNorm_stable_of_supNormOpenMoveInvariantOfCardLt [IsLocalRing k] (hTo : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hQ : StableBump.SupNormPowIsAdmissibleIdealNorm k) (hMv : SupNormOpenMoveInvariantOfCardLt k) (hGa : SupNormEqIdealNormGaussPointOfCardLt k) : ExistsStableIdealOfSupIdealNorm k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hFrobeniusLiftBase hAC hCy hUnc F₀ N X' hbase hbig J hJ
  obtain ⟨Jst, D, hD, hq, hst⟩ := hQ K K' p O V κ red eB mt sB tB φB hFrobeniusLiftBase hAC hCy F₀ N X' hbase hbig J hJ
  refine ⟨Jst, D, hD, ⟨hq, hq.1, hq.2.1, hq.2.2, ?_⟩, fun w hw =>
    ⟨hst w hw, hGa K K' p O V κ red eB mt sB tB φB hFrobeniusLiftBase hAC hCy hUnc F₀ N X' hbase hbig J hJ w hw⟩⟩
  intro P hP Q hMove
  obtain ⟨wP, hwP⟩ := hTo mt tB K' p O V hCy P
  obtain ⟨wQ, hwQ⟩ := hTo mt tB K' p O V hCy Q
  rw [StableBump.untiltIdealNorm_eq_idealNorm_of_liesOver hwP, StableBump.untiltIdealNorm_eq_idealNorm_of_liesOver hwQ, hst wQ (StableBump.mem_boundaryTube_of_liesOver hwQ hMove.2.1),
    hst wP (StableBump.mem_boundaryTube_of_liesOver hwP hP),
    hMv K K' p O V κ red eB mt sB tB φB hFrobeniusLiftBase hAC hCy hUnc F₀ N X' hbase hbig J hJ P Q wP wQ hMove hwP hwQ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint.supNorm_stable_principal_of_idealNormLeSupNorm [IsLocalRing k] (hM : ModelProperties k) (hG1 : GaussPointExistsUnique k) (hG3 : GaussPointIdempotentAndOpenMoveInvariant k) (hGa : SupNormEqIdealNormGaussPointOfCardLt k) (hGe : StableBump.IdealNormLeSupNorm k)
    (hPr : StableBump.IsPrincipalAtOfNormPowLe k) : PrincipalAtCenterOfStableIdeal k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hFrobeniusLiftBase hAC hCy hUnc F₀ N X' hbase hbig J Jst D hJ hD _ hst W w ξ hW hξ hw hc
    m hm n hn hmono
  have hsub : ∀ w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F {ξ}, w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X := by
    intro w' hw'
    refine ⟨?_, hw'.2⟩
    rw [← (hM.var hW).2.2.2.2.1]
    obtain ⟨h1, h2, R, hR, hcR⟩ := hw'.1
    exact ⟨h1, h2, R, (Set.mem_singleton_iff.mp hR) ▸ hξ, hcR⟩
  have hg := (hG1 K K' p O V κ red eB mt sB tB φB hFrobeniusLiftBase hAC hCy hUnc F₀ N 0 X' hbase hbig w hw).2.2.2
  have hgξ : gaussPoint V tB N X' w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F {ξ} := ⟨⟨hg.1.1, hg.1.2.1, ξ, rfl, hc⟩, hg.2⟩
  apply hPr K' 0 X'.F W ξ J m (D * n) hW hξ hJ hm (Nat.mul_pos hD hn)
  · intro w' hw'
    rw [pow_mul, ← hmono w' hw', hst w' (hsub w' hw')]
    exact pow_le_pow_left₀ (pow_nonneg (StableBump.idealNorm_nonneg _ _ _) _)
      (pow_le_pow_left₀ (StableBump.idealNorm_nonneg _ _ _)
        (hGe K K' p O V κ red eB mt sB tB φB hFrobeniusLiftBase hAC hCy F₀ N X' hbase hbig J hJ w' (hsub w' hw')) _) _
  · refine ⟨gaussPoint V tB N X' w, hgξ, ?_⟩
    rw [pow_mul, ← hmono _ hgξ, hst _ hg, hGa K K' p O V κ red eB mt sB tB φB hFrobeniusLiftBase hAC hCy hUnc F₀ N X' hbase hbig J hJ _ hg,
      (hG3 K K' p O V κ red eB mt sB tB φB hFrobeniusLiftBase hAC hCy hUnc F₀ N 0 X' hbase hbig w hw).1]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormGaussPoint
