import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
universe u

namespace MonomialNormOnUnitBall
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.untiltIdealNorm_eq_of_eq_span (hCy : UntiltFieldIsValued Vp) {V : PointSpace Λ K} (hsep : SeparatedCenters.IsSeparated V) {J : IdealSheaf Λ K} {X : UntiltPoint Vp Λ K t}
    {R : Subalgebra Λ K} (hRV : R ∈ V) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R) {g : K} (hg : J R = spanIn R {g}) (hgR : g ∈ R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J X = X.seminorm g := by
  have up : ∀ y ∈ {x | ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R ∧ ∃ f ∈ J R, x = X.seminorm f}, y ≤ X.seminorm g := by
    rintro y ⟨R', hR', hc', f, hf, rfl⟩
    obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy hsep X hR' hRV hc' hc
    rw [hg] at hf
    obtain ⟨r, rfl⟩ := SeparatedCenters.mem_spanIn_singleton.1 hf
    rw [valuation_mul hCy X (hc.1 r.2) (hc.1 hgR)]
    exact mul_le_of_le_one_left (valuation_nonneg X g) (hc.2 r r.2).1
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine le_antisymm (Real.sSup_le up (valuation_nonneg X g)) ?_
  exact le_csSup ⟨X.seminorm g, up⟩ ⟨R, hRV, hc, g, by rw [hg]; exact Submodule.subset_span rfl, rfl⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.mem_monomials_of_pullback_eq_span [FaithfulSMul Λ K] (hCy : UntiltFieldIsValued Vp) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {J : IdealSheaf Λ K} (hJQ : F.IsAdmissibleIdeal F.X J)
    {R R0 : Subalgebra Λ K} (hR0 : R0 ∈ F.X) (hd : Dominates R R0) (P : UntiltPoint Vp Λ K t) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {g : K}
    (hg : pullback F.X J R = spanIn R {g}) : g ∈ boundaryMonoid (frameBoundaryIdeal F) R := by
  have hX := exists_chart_of_isNormalVariety F.var
  have hsub : ∀ R ∈ F.X, J R ⊆ R := SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover F.X J hJQ.1 hX
  have hg' : spanIn R {f | ∃ R'' ∈ F.X, Dominates R R'' ∧ f ∈ J R''} = spanIn R {g} := hg
  have hgR : g ∈ R := SeparatedCenters.mem_of_pullback_eq_spanIn_singleton hsub hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨A, hA, hR0A, hAV⟩ := hX R0 hR0
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hJS⟩ := hJQ.1 A hA hAV
    have hfJ : f ∈ J R0 := by rw [hJS R0 hR0A]; exact Submodule.subset_span hfS
    have h1 : f ∈ spanIn R {(0 : K)} := by rw [← hg']; exact Submodule.subset_span ⟨R0, hR0, hd, hfJ⟩
    obtain ⟨r, hr⟩ := SeparatedCenters.mem_spanIn_singleton.1 h1
    rw [mul_zero] at hr
    exact hf0 hr.symm
  refine ⟨hgR, hg0, ?_⟩
  show spanIn R {f | ∃ Rx ∈ F.X, Dominates R Rx ∧ f ∈ F.π Rx} ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {g}
  apply SeparatedCenters.spanIn_subset_radicalIn hgR
  rintro f ⟨Rx, hRx, hdx, hf⟩
  have c1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P Rx := UntiltFieldNorm.isCenter_of_dominates hc hdx
  have c2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R0 := UntiltFieldNorm.isCenter_of_dominates hc hd
  obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy (SeparatedCenters.isSeparated_of_subset_isNormalVariety F.var subset_rfl) P hRx hR0 c1 c2
  have hfpull : f ∈ pullback F.X F.π Rx := Submodule.subset_span ⟨Rx, hRx, ⟨le_rfl, subset_rfl⟩, hf⟩
  obtain ⟨hfR0, n, hn⟩ := hJQ.2.2 Rx hRx hfpull
  refine ⟨hd.1 hfR0, n, ?_⟩
  exact SeparatedCenters.spanIn_subset_spanIn_of_le hd.1 (fun y hy => by rw [← hg']; exact Submodule.subset_span ⟨Rx, hRx, hd, hy⟩) hn

end MonomialNormOnUnitBall

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.constantOfPrincipal_of_normalizedBlowupVariety {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Λ : Type u) [CommRing Λ] (Vp : PerfectCompleteValuation p O) {mt : ℕ} (t : Fin mt → Λ) (hNV : NormalizedBlowupIsVariety Λ) :
    TorusFrameHypotheses.ConstOnUnitBallOfPrincipal Λ Vp t := by
  intro K _ _ _ j F W V J P R hWm hVW _hsnc hJQ _hP hRV hPR hpr Q hPQ
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hsep : SeparatedCenters.IsSeparated V := SeparatedCenters.isSeparated_of_subset_isNormalVariety (SeparatedCenters.isNormalVariety_of_isBlowupModel hNV F hWm) hVW.1
  obtain ⟨R', hR'V, hsg, -, hmono⟩ := hPQ
  obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy hsep P hR'V hRV hsg.1 hPR
  obtain ⟨g, hg⟩ := hpr
  obtain ⟨J0, -, hWeq⟩ := hWm
  have hR'W : R' ∈ normalizedBlowup F.X J0 := hWeq ▸ hVW.1 hR'V
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hR'W
  have hgm := MonomialNormOnUnitBall.mem_monomials_of_pullback_eq_span hCy F hJQ hR0 hd P hPR hg
  obtain ⟨b, -, hPb, hQb⟩ := hmono g hgm (hsg.1.1 hgm.1) (hsg.2.1.1 hgm.1)
  rw [MonomialNormOnUnitBall.untiltIdealNorm_eq_of_eq_span hCy hsep hR'V hsg.2.1 hg hgm.1, MonomialNormOnUnitBall.untiltIdealNorm_eq_of_eq_span hCy hsep hR'V hPR hg hgm.1,
    UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt hCy hN _ hPb, UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt hCy hN _ hQb]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
