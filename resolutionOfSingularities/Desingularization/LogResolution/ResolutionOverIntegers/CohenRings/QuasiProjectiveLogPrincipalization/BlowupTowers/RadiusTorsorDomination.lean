import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupTowerConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltPointsLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {mt : ℕ} {t : Fin mt → Λ} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.mem_boundaryPoints_of_liesOver_of_isCentredAt {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {w : LocalSeminorm Λ K} (hw : w ∈ F.normSphere) {P : UntiltPoint Vp Λ K t} (hP : P.LiesOver w)
    {A : PointSpace Λ K} {R : Subalgebra Λ K} (hR : R ∈ A) (hc : w.IsCentredAt R) : P ∈ boundaryPoints (Vp := Vp) (t := t) F A := by
  have hlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P < 1 := by rw [untiltIdealNorm_eq_idealNorm_of_liesOver hP]; exact idealNorm_boundaryIdeal_lt_one hw
  refine ⟨⟨?_, ?_, ⟨R, hR, (isCenter_iff_isCenteredAt_of_liesOver hP R).2 hc⟩, hlt⟩, hlt⟩
  · rw [← hP.1]; exact hw.1.1
  · rw [← hP.1]; exact hw.1.2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.untiltIdealNorm_congr {W : PointSpace Λ K} {J J' : IdealSheaf Λ K} (h : ∀ R ∈ W, J R = J' R) (Q : UntiltPoint Vp Λ K t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J' Q := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  congr 1
  ext x
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.constantOnDisc_congr {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {W A : PointSpace Λ K} {J J' : IdealSheaf Λ K} (h : ∀ R ∈ A, J R = J' R)
    {P : UntiltPoint Vp Λ K t} (hc : IsConstOnUnitBall F W A J P) : IsConstOnUnitBall F W A J' P := by
  intro Q hQ
  rw [← untiltIdealNorm_congr h Q, ← untiltIdealNorm_congr h P]
  exact hc Q hQ

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂] [FaithfulSMul Λ K] [FaithfulSMul Λ K₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses.exists_dominates_of_over_radiusTorsor (hTO : RadiusTorsorDominatesBase Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)} {T : K₂} {r₀ : ℕ}
    {V : PointSpace Λ K} (hr₀ : 0 < r₀) (hRadiusTorsor : IsRadiusTorsorVariable F F₂ T r₀) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    (hVd : IsSncDomain F (fun _ => True) V) {W : PointSpace Λ K₂} (hW : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W (radiusTorsor F V r₀ T)) :
    ∀ R ∈ W, ∃ RV ∈ V, Dominates (comapBase (K := K) R) RV := by
  intro R hR
  obtain ⟨R', hR', hd⟩ := hW R hR
  obtain ⟨RV, hRV, hd'⟩ := hTO K K₂ j F F₂ T r₀ V hr₀ hRadiusTorsor hπ hVd R' hR'
  exact ⟨RV, hRV, dominates_trans (dominates_comapBase hd) hd'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusFrameHypotheses
