import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.MaximumOnUnitDisc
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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowHypotheses end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace WindowHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowHypotheses
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {eqv : PointSpace Λ K → Prop}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.WindowHypotheses.windowHypotheses_congr {V : PointSpace Λ K} {T T' : IdealSheaf Λ K} {r₀ : ℕ} (h : ∀ R ∈ V, T R = T' R)
    (hw : WindowHypotheses (p := p) F eqv V T r₀) : WindowHypotheses (p := p) F eqv V T' r₀ := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨hI, hInv, hm⟩, hr, h8⟩ := hw
  refine ⟨h1, h2, h3, h4, h5, ⟨?_, ?_, ?_⟩, ?_, h8⟩
  · intro A hA hAV
    obtain ⟨S, hS1, hS2, hS3, e⟩ := hI A hA hAV
    exact ⟨S, hS1, hS2, hS3, fun R hR => by rw [← h R (hAV hR)]; exact e R hR⟩
  · intro A hA hGA hAV
    obtain ⟨S, hS1, hS2, e⟩ := hInv A hA hGA hAV
    exact ⟨S, hS1, hS2, fun R hR => by rw [← h R (hAV hR)]; exact e R hR⟩
  · intro R hR
    obtain ⟨m, hm1, e⟩ := hm R hR
    exact ⟨m, hm1, by rw [← h R hR]; exact e⟩
  · intro R hR t ht
    exact hr R hR t (by rw [h R hR]; exact ht)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.WindowHypotheses.exists_isCenter_of_le_of_dominates {V : ℕ → PointSpace Λ K} {L : ℕ}
    (hst : ∀ i < L, ∀ R ∈ V (i + 1), ∃ R₀ ∈ V i, Dominates R R₀) (Q : UntiltPoint Vp Λ K t) :
    ∀ m, m ≤ L → (∃ R ∈ V m, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) → ∀ i ≤ m, ∃ R ∈ V i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R := by
  intro m
  induction m with
  | zero => intro _ h i hi; rw [Nat.le_zero.1 hi]; exact h
  | succ m ih =>
    intro hm h i hi
    rcases Nat.lt_or_ge i (m + 1) with hlt | hge
    · obtain ⟨R, hR, hc⟩ := h
      obtain ⟨R₀, hR₀, hd⟩ := hst m (by omega) R hR
      exact ih (by omega) ⟨R₀, hR₀, MoveCenter.isCenter_of_dominates hc hd⟩ i (by omega)
    · rw [show i = m + 1 by omega]; exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.WindowHypotheses.isNormalVariety_of_windowHypotheses (hV : VarietyProperties Λ) (hM : ModelProperties Λ) {V : PointSpace Λ K} {T : IdealSheaf Λ K} {r₀ : ℕ}
    (hw : WindowHypotheses (p := p) F eqv V T r₀) (hne : V.Nonempty) : IsNormalVariety V := by
  obtain ⟨W, hW, hVW⟩ := hw.1
  exact hV.openVar K V W (hM.var hW).1 hVW hne

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.WindowHypotheses.liesOver_space_of_windowHypotheses (hM : ModelProperties Λ) {V : PointSpace Λ K} {T : IdealSheaf Λ K} {r₀ : ℕ} (hw : WindowHypotheses (p := p) F eqv V T r₀) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X := by
  obtain ⟨W, hW, hVW⟩ := hw.1
  intro R hR
  exact (hM.var hW).2.2.1.1 R (hVW.1 hR)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.WindowHypotheses.untiltIdealNorm_pullback (hP : ValuativePointProperties Λ) {W W' : PointSpace Λ K} {J : IdealSheaf Λ K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W')
    (ho : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W' W) (hJ : IsCoherentIdeal W J) (Q : UntiltPoint Vp Λ K t) (hc : ∃ R ∈ W', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W' (pullback W J) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J Q := by
  have hO : Q.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) Q) := ⟨rfl, fun _ => rfl⟩
  rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO, GaussPoint.untiltIdealNorm_eq_idealNorm hO]
  obtain ⟨R, hR, hcR⟩ := hc
  exact hP.norm_pull hW hW' ho hJ ⟨R, hR, (GaussPoint.isCenter_iff_isCenteredAt hO).1 hcR⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.WindowHypotheses.untiltIdealNorm_nonneg (W : PointSpace Λ K) (J : IdealSheaf Λ K) (Q : UntiltPoint Vp Λ K t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J Q := by
  apply Real.sSup_nonneg
  rintro x ⟨R, -, -, f, -, rfl⟩
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) Q).nonneg f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.WindowHypotheses.untiltIdealNorm_le_one_of_isCenter (hP : ValuativePointProperties Λ) {W : PointSpace Λ K} {J : IdealSheaf Λ K} (hW : IsNormalVariety W) (hJ : IsCoherentIdeal W J)
    (Q : UntiltPoint Vp Λ K t) (hc : ∃ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J Q ≤ 1 := by
  have hO : Q.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) Q) := ⟨rfl, fun _ => rfl⟩
  rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO]
  obtain ⟨R, hR, hcR⟩ := hc
  exact (hP.norm_ops hW hJ hJ ⟨R, hR, (GaussPoint.isCenter_iff_isCenteredAt hO).1 hcR⟩).2.2.2.2.2.1

end
end WindowHypotheses
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
