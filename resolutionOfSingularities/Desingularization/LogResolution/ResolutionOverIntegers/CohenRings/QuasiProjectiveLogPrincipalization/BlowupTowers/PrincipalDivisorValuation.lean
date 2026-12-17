import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PowMemSpanOfNormPowLe
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SupNextLevelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SeminormPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanInAndPointValues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.EtaleChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.principalDivisorValuation (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    PowMemSpanOfNormPowLe Λ p κ red s t φ := by
  intro K _ _ _ j F O _ _ _ Vp hOP hAC W V hWm hVW x hx hPex f h D hD hfx hhx hh0 hineq
  obtain ⟨P, hP, hPx⟩ := hPex
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hOP.1
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hOP.1
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hOP.1
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hOP.1 hFN
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hOP.1
  have hVT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativeCriterion Λ hOP.1
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hOf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormPointLiftsToUntiltPoint Λ t κ p :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.seminormPointLiftsToUntiltPoint_of_seminormsRealizedByUntilts Λ p κ red s t φ hOP.1 (fun O _ _ _ V => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.seminormsRealizedByUntilts V κ)
  have hVv : IsNormalVariety V := hV.openVar K V W (hM.var hWm).1 hVW ⟨x, hx⟩
  obtain ⟨RX, hRX, hdX⟩ : ∃ RX ∈ F.X, Dominates x RX := by
    obtain ⟨J0, -, hJ0⟩ := hWm
    have h1 := hVW.1 hx
    rw [hJ0] at h1
    exact PullbackUnderDomination.exists_dominates_of_mem_normalizedBlowup h1
  have hnorm : IsNormal x := NormalizedBlowupCalculus.isNormal_of_mem hB hV hVv hx
  have hxpt : IsChartPoint x := NormalizedBlowupCalculus.isChartPoint_of_mem hV hVv hx
  rw [← IntegralClosureProperties.idealIntegralClosure_singleton_of_isNormal hB hnorm]
  refine (hVT.test hxpt (Set.finite_singleton h) ⟨h, rfl, hh0⟩).2 ?_
  intro w hwtop hwc
  refine ⟨h, rfl, ?_⟩
  have hp : F.p = p := hOP.2.1
  have hPRX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P RX := UntiltFieldNorm.isCenter_of_dominates hPx hdX
  have hsubX : ∀ R ∈ F.X, F.π R ⊆ R := SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover F.X F.π F.idl (GaussPointExistence.isOpenSubspace_self F.var).2
  have hπle : ∀ g ∈ F.π RX, P.seminorm g ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := fun g hg =>
    le_csSup ⟨1, by rintro t ⟨R, hR, hc, g', hg', rfl⟩; exact (hc.2 g' (hsubX R hR hg')).1⟩ ⟨RX, hRX, hPRX, g, hg, rfl⟩
  have hpX : (F.p : K) ∈ F.π RX := F.pπ RX hRX
  rw [hp] at hpX
  have hpU : ¬ IsUnitIn RX (p : K) := (hPRX.2 _ (hsubX RX hRX hpX)).2.1 (lt_of_le_of_lt (hπle _ hpX) hP.2)
  have hpUx : ¬ IsUnitIn x (p : K) := (hdX.2 ⟨hsubX RX hRX hpX, hpU⟩).2
  have hwp : w.v (p : K) < 1 := ((hwc.2 _ (Subalgebra.natCast_mem x p)).2).2 hpUx
  have hcX := UntiltIdealNormOnTower.isCentredAt_of_dominates hwc hdX
  have hwt : w ∈ F.tube F.X := PrincipalIdealNorm.mem_tube_of_point_eq_top hM (hM.self F).1 hRX hwtop hcX hRX
  have hwt' : ∀ i, w.v (algebraMap Λ K (t i)) < 1 := fun i => by
    have htX : algebraMap Λ K (t i) ∈ F.π RX := hOP.2.2.1 RX hRX i
    have htU : ¬ IsUnitIn RX (algebraMap Λ K (t i)) :=
      (hPRX.2 _ (hsubX RX hRX htX)).2.1 (lt_of_le_of_lt (hπle _ htX) hP.2)
    have htUx : ¬ IsUnitIn x (algebraMap Λ K (t i)) := (hdX.2 ⟨hsubX RX hRX htX, htU⟩).2
    exact ((hwc.2 _ (hdX.1 (hsubX RX hRX htX))).2).2 htUx
  obtain ⟨Q, hQo⟩ := hOf K O Vp hAC hOP.2.2.2.1 j F hp w hwt hwp hwt'
  have h1π : (1 : K) ∉ F.π RX := fun h1 => by
    have := lt_of_le_of_lt (hπle 1 h1) hP.2
    rw [show P.seminorm 1 = 1 from (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm hCy P).one] at this
    exact lt_irrefl _ this
  have hπ1 : idealNorm F.X F.π w < 1 := by
    have hn := hPt.norm_ops F.var F.idl F.idl ⟨RX, hRX, hcX⟩
    exact lt_of_le_of_ne hn.2.2.2.2.2.1 (fun e => h1π ((hn.2.2.2.2.2.2 RX hRX hcX).1 e))
  have hQc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q x := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.isCenter_iff_isCenteredAt hQo).2 hwc
  have hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π Q < 1 := by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hQo]; exact hπ1
  have hQz : Q ∈ boundaryPoints (Vp := Vp) F V := ⟨⟨hQo.1 ▸ hwt.1, hQo.1 ▸ hwt.2.1, ⟨x, hx, hQc⟩, hu⟩, hu⟩
  have hq := hineq Q hQz hQc
  rw [← hQo.2 f, ← hQo.2 h] at hq
  have hfw : f ∈ w.R := by rw [hwtop]; exact Algebra.mem_top
  rw [NormalizedBlowupCalculus.localSeminorm_pow w hfw D]
  exact hq

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
