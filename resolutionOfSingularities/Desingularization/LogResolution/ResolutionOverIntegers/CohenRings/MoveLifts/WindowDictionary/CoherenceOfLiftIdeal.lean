import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltCorrespondenceConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace TiltIdealCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement
def LiftIdealIsCoherent (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ J : IdealSheaf Λ KV, IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) → IsCoherentIdeal yy.tiltData.T.F.X (liftIdeal yy J)

theorem liftIdealPowNormEq_of_liftIdealIsCoherent (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    (hU : LiftIdealIsCoherent p Λ kb) (hPt : ValuativePointProperties Λ) : LiftIdealPowNormEq p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy L hL D w hw
  have hidl := hU O Vp red t KV F eqv V Tv r₀ om hstd yy L hL.1 hL.2.2.1
  have hfaith : FaithfulSMul Λ yy.tiltData.Kh := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have e : algebraMap Λ yy.tiltData.Kh = yy.tiltData.ι.toRingHom.comp (algebraMap Λ KV) := yy.tiltData.ι.comp_algebraMap.symm
    rw [e]
    exact yy.tiltData.ι.toRingHom.injective.comp (FaithfulSMul.algebraMap_injective Λ KV)
  obtain ⟨R, hR, hc⟩ := hw.2.2
  exact (hPt.norm_ops yy.tiltData.T.F.var hidl hidl ⟨R, hR.1, hc⟩).2.2.1 D

end TiltIdealCorrespondence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
