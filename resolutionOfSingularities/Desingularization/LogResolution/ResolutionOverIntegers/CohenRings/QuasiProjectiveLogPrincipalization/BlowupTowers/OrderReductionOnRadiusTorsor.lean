import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorBallLifts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableModelGoodNearStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.IdealNormOnRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.OrderConditionRestrictedTorusFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.PrincipalBoundaryGerm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallLiftToRadiusTorsor
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.IdealNormBounds end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.IdealNormBounds

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace UntiltIdealNormBounds
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.IdealNormBounds
variable {Λ : Type u} [CommRing Λ] {K K₂ : Type u} [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltIdealNormBounds.untiltIdealNorm_le_one {W : PointSpace Λ K₂} {J : IdealSheaf Λ K₂} (hJ : ∀ R' : Subalgebra Λ K₂, J R' ⊆ R')
    (Q : UntiltPoint Vp Λ K₂ t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J Q ≤ 1 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine Real.sSup_le ?_ zero_le_one
  rintro t ⟨R, -, hc, f, hf, rfl⟩
  exact (hc.2 f (hJ R hf)).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltIdealNormBounds.untiltIdealNorm_nonneg (W : PointSpace Λ K₂) (J : IdealSheaf Λ K₂) (Q : UntiltPoint Vp Λ K₂ t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J Q := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine Real.sSup_nonneg ?_
  rintro t ⟨R, -, -, f, -, rfl⟩
  unfold UntiltPoint.seminorm; split_ifs <;> simp

end UntiltIdealNormBounds

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.orderReductionOnRadiusTorsorFrames_of_idealNormEq (hB : BallLiftsToRadiusTorsor Λ p κ red s t φ) (hN : IdealNormEqOnRadiusTorsor Λ p κ red s t φ) : OrderReductionOnRadiusTorsorFrames Λ p κ red s t φ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ O _ _ _ Vp hprem hAC V T r₀ If mm P P' c hV hpr hr0 htors hmI hmInv hmono
    hsnc hIf hP hres hP' hT hg
  obtain ⟨hz, hgr⟩ := hg
  have hsub : ∀ R' : Subalgebra Λ K₂, pullToExtension (K' := K₂) F.X If R' ⊆ R' :=
    IdealNormBounds.pullToExtension_subset (fun R hR => EmptyNormSphere.subset_of_isCoherentIdeal F.var hIf hR)
  have hcP' : ∃ R ∈ normalizedBlowup (StablePrincipalization.radiusTorsor F V r₀ T) mm, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R := hP'.1.2.2.1
  refine ⟨?_, ?_⟩
  · rw [hN K K₂ j F F₂ O Vp hprem V T r₀ mm If P P' hV hpr hr0 htors hmI hmInv hmono hsnc hIf hres hcP']
    exact hz
  · intro r hr hr1
    refine le_trans (hgr r hr hr1) (Real.sSup_le ?_ (Real.sSup_nonneg ?_))
    · rintro t ⟨Q, hQ, rfl⟩
      obtain ⟨Q', hres', hc', hQ'⟩ := hB K K₂ j F F₂ O Vp hprem hAC V T r₀ mm P P' hV hpr hr0 htors hmI hmInv
        hmono hsnc hP hres hP' hT r Q hr hr1 hQ
      rw [← hN K K₂ j F F₂ O Vp hprem V T r₀ mm If Q Q' hV hpr hr0 htors hmI hmInv hmono hsnc hIf hres' hc']
      refine le_csSup ⟨1, ?_⟩ ⟨Q', hQ', rfl⟩
      rintro t ⟨Q'', -, rfl⟩
      exact UntiltIdealNormBounds.untiltIdealNorm_le_one hsub Q''
    · rintro t ⟨Q'', -, rfl⟩
      exact UntiltIdealNormBounds.untiltIdealNorm_nonneg _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.orderReductionOnRadiusTorsorFrames_of_ballLifts (hB : BallLiftsToRadiusTorsor Λ p κ red s t φ) : OrderReductionOnRadiusTorsorFrames Λ p κ red s t φ :=
  orderReductionOnRadiusTorsorFrames_of_idealNormEq Λ p κ red s t φ hB (idealNormEqOnRadiusTorsor Λ p κ red s t φ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.orderReductionOnRadiusTorsorFrames_of_liftedPointInBall (hC : LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ) : OrderReductionOnRadiusTorsorFrames Λ p κ red s t φ :=
  orderReductionOnRadiusTorsorFrames_of_ballLifts Λ p κ red s t φ (ballLiftsToRadiusTorsor_of_liftedPointInBallOnTorsorBlowup Λ p κ red s t φ hC)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
