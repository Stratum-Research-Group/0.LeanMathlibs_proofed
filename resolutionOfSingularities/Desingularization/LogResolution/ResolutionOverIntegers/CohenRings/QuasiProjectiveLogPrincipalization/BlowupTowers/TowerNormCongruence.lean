import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OrderReductionOnFrames
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TowerExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.IdealNormOnUnitDisc
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorCongr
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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableBlowupLevel end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableBlowupLevel

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace OrderReductionCongr
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableBlowupLevel

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.OrderReductionCongr.untiltIdealNorm_congr {W : PointSpace Λ K} {J J' : IdealSheaf Λ K} (h : ∀ R ∈ W, J R = J' R) (P : UntiltPoint Vp Λ K tb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J' P := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rw [← h R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rw [h R hR]; exact hf, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.OrderReductionCongr.ballSupNorm_congr {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {V : PointSpace Λ K} {T I I' : IdealSheaf Λ K} (h : ∀ R ∈ V, I R = I' R)
    (P : UntiltPoint Vp Λ K tb) : ballSupNorm F V T I P = ballSupNorm F V T I' P := by
  have e : ∀ Q : UntiltPoint Vp Λ K tb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I' Q :=
    untiltIdealNorm_congr h
  simp only [ballSupNorm, e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.OrderReductionCongr.isTowerLevel_congr {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K tb) {V V' : PointSpace Λ K} {T I₀ I₀' I J : IdealSheaf Λ K}
    {D : ℕ} (h : ∀ R ∈ V, I₀ R = I₀' R) (hs : IsTowerLevel (Vp := Vp) (t := tb) F om V V' T I₀ I J D) :
    IsTowerLevel (Vp := Vp) (t := tb) F om V V' T I₀' I J D := by
  obtain ⟨a, b, c, d, e, f, g⟩ := hs
  exact ⟨a, b, c, d, e, f, fun P hP => (g P hP).trans (by rw [ballSupNorm_congr F h])⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.OrderReductionCongr.idealNormGrowsLinearlyOnBalls_congr {π : IdealSheaf Λ K} {V : PointSpace Λ K} {J J' : IdealSheaf Λ K} {P : UntiltPoint Vp Λ K tb} {c : ℝ}
    (h : ∀ R ∈ V, J R = J' R) (hg : IdealNormGrowsLinearlyOnBalls π V J P c) : IdealNormGrowsLinearlyOnBalls π V J' P c := by
  have e : ∀ Q : UntiltPoint Vp Λ K tb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J' Q :=
    untiltIdealNorm_congr h
  unfold IdealNormGrowsLinearlyOnBalls at hg ⊢
  simp only [e] at hg
  exact hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.OrderReductionCongr.isCenter_of_dominates {P : UntiltPoint Vp Λ K tb} {x R : Subalgebra Λ K} (hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P x) (hd : Dominates x R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
  refine ⟨hd.1.trans hx.1, fun f hf => ⟨(hx.2 f (hd.1 hf)).1, ⟨fun hlt hU => ?_, fun hnU => ?_⟩⟩⟩
  · exact (hx.2 f (hd.1 hf)).2.1 hlt ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · exact (hx.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnU⟩).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.OrderReductionCongr.mem_boundaryPoints_of_isCenter {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {A : PointSpace Λ K} {P : UntiltPoint Vp Λ K tb} (hP : P ∈ boundaryPoints F F.X)
    {R : Subalgebra Λ K} (hR : R ∈ A) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) : P ∈ boundaryPoints F A :=
  ⟨⟨hP.1.1, hP.1.2.1, ⟨R, hR, hc⟩, hP.1.2.2.2⟩, hP.2⟩

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.OrderReductionCongr.equivarianceIsPreserved_true {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K tb) : EquivarianceIsPreserved F om (fun _ => True) :=
  fun _ _ _ _ _ _ _ _ _ => trivial

end

end OrderReductionCongr
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
