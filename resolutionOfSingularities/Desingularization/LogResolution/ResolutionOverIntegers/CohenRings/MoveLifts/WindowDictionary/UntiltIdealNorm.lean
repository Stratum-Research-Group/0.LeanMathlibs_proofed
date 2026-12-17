import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryTubePoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
namespace BallSupremumNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem le_untiltIdealNorm_of_mem (hPt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) {V : PointSpace k K} (hVv : IsNormalVariety V)
    (hVo : ∀ R ∈ V, ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J)
    {P : UntiltPoint Vp k K t} {R : Subalgebra k K} (hR : R ∈ V) (hc : IsCenter P R) {f : K} (hf : f ∈ J R) :
    P.seminorm f ≤ untiltIdealNorm V J P := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hov : P.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P) := ⟨rfl, fun _ => rfl⟩
  have hcw := (GaussPoint.isCenter_iff_isCenteredAt hov).1 hc
  obtain ⟨A, hA, hRA, hAV⟩ := hVo R hR
  obtain ⟨S, hSf, hSA, ⟨f0, hf0, -⟩, hJS⟩ := hJ A hA hAV
  have hSR : S ⊆ R := by
    obtain ⟨q, -, hRq⟩ := hRA
    rw [hRq]
    exact hSA.trans (le_localizationAt A q)
  rw [GaussPoint.untiltIdealNorm_eq_idealNorm hov]
  exact (hPt.norm hVv hR hcw hSf ⟨f0, hf0⟩ hSR (hJS R hRA)).2 f hf

theorem untiltIdealNorm_integralClosureIdeal (hPt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) {V : PointSpace k K} (hVv : IsNormalVariety V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J)
    {P : UntiltPoint Vp k K t} {R : Subalgebra k K} (hR : R ∈ V) (hc : IsCenter P R) :
    untiltIdealNorm V (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal J) P = untiltIdealNorm V J P := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hov : P.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P) := ⟨rfl, fun _ => rfl⟩
  rw [GaussPoint.untiltIdealNorm_eq_idealNorm hov, GaussPoint.untiltIdealNorm_eq_idealNorm hov]
  exact (hPt.norm_ops hVv hJ hJ ⟨R, hR, (GaussPoint.isCenter_iff_isCenteredAt hov).1 hc⟩).2.2.2.1

end
end BallSupremumNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
