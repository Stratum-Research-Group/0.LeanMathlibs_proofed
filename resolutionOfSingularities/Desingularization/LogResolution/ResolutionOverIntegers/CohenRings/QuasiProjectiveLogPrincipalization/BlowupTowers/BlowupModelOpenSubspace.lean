import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DominatedPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ConstantNormOfPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.IdealNormOnUnitDisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerPropertiesAtRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LogStepPreservation
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → Λ} {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {om : UntiltPointRel Vp Λ K tb}
  {nb : ℕ} {tb : Fin nb → Λ} {κ : Type u} [Field κ] [CharP κ p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.isMonomialRadiusStable_congr {V A : PointSpace Λ K} {T T' J : IdealSheaf Λ K} (he : ∀ R ∈ V, T R = T' R)
    (h : IsMonomialRadiusStable F om V T A J) : IsMonomialRadiusStable F om V T' A J := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun P hP Q hm => h.2.2.2 P hP Q ?_⟩
  unfold IsMonomialRadiusMove at hm ⊢
  rwa [TorusFrameHypotheses.untiltIdealNorm_congr he]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.ballSupNorm_congr {V : PointSpace Λ K} {T T' I I' : IdealSheaf Λ K} (hT : ∀ R ∈ V, T R = T' R) (hI : ∀ R ∈ V, I R = I' R)
    (P : UntiltPoint Vp Λ K tb) : ballSupNorm F V T I P = ballSupNorm F V T' I' P := by
  unfold ballSupNorm
  rw [TorusFrameHypotheses.untiltIdealNorm_congr hT]
  simp_rw [TorusFrameHypotheses.untiltIdealNorm_congr hI]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.isOpenSubspace_trans {A B C : PointSpace Λ K} (h1 : IsOpenSubspace A B) (h2 : IsOpenSubspace B C) : IsOpenSubspace A C :=
  ⟨h1.1.trans h2.1, h1.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.exists_isBlowupModel_isOpenSubspace_normalizedBlowup [FaithfulSMul Λ K] (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ) {Wm W : PointSpace Λ K} {J : IdealSheaf Λ K}
    (hWm : F.IsBlowupModel Wm) (hWWm : IsOpenSubspace W Wm) (hne : W.Nonempty) (hinv : F.G.IsCoveredByHomogeneousCharts W) (hJ : F.IsAdmissibleIdeal W J) :
    ∃ Wm', F.IsBlowupModel Wm' ∧ IsOpenSubspace (normalizedBlowup W J) Wm' := by
  have hcu := hM.closeUp K j F Wm W J hWm hWWm hne hinv hJ
  have hW' := hM.isModel_blowup hWm hcu.1
  have hres := hN.res (hM.var hWm).1 hcu.1.1 hWWm
  have hcg : normalizedBlowup W (extendByClosure W J) = normalizedBlowup W J := hN.congr (fun R hR => hcu.2 R hR)
  exact ⟨_, hW', hcg ▸ hres.2⟩
end

end LogStepPreservation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
