import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PrincipalAfterLogSteps
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltFieldNorm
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
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
universe u

namespace LogBlowupTower
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → Λ} {j : ℕ}

omit [FaithfulSMul Λ K] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.seminorm_boundaryMonoid_eq_of_inIntrinsicUnitBall {π : IdealSheaf Λ K} {R : Subalgebra Λ K} {P Q : UntiltPoint Vp Λ K tb} (h : InIntrinsicUnitBall π R P Q) :
    ∀ m ∈ boundaryMonoid π R, Q.seminorm m = P.seminorm m := fun m hm => by
  obtain ⟨b, -, hPb, hQb⟩ := h.2.2 m hm (h.1.1.1 hm.1) (h.1.2.1.1 hm.1)
  rw [UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) _ hPb,
    UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) _ hQb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.untiltIdealNorm_eq_of_isPrincipalAt_of_dominates (F : EquivariantBoundaryVariety Λ K j) {V W : PointSpace Λ K} {J : IdealSheaf Λ K} (hWm : F.IsBlowupModel W) (hVW : IsOpenSubspace V W)
    (hVv : IsNormalVariety V) (hJQ : F.IsAdmissibleIdeal V J) {P Q : UntiltPoint Vp Λ K tb} {R R0 : Subalgebra Λ K} (hR0 : R0 ∈ V)
    (hd : Dominates R R0) (hsg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P Q R)
    (hmono : ∀ m ∈ boundaryMonoid (frameBoundaryIdeal F) R, Q.seminorm m = P.seminorm m)
    (hPr : IsPrincipalAt (pullback V J) R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hsep : SeparatedCenters.IsSeparated V := SeparatedCenters.isSeparated_of_subset_isNormalVariety hVv subset_rfl
  have hsub : ∀ R ∈ V, J R ⊆ R := SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover V J hJQ.1 hVW.2
  obtain ⟨g, hg⟩ := hPr
  have eP := UntiltFieldNorm.untiltIdealNorm_eq_seminorm_generator hCy hsep hsub hR0 hd hsg.1 hg
  have eQ := UntiltFieldNorm.untiltIdealNorm_eq_seminorm_generator hCy hsep hsub hR0 hd hsg.2.1 hg
  have hg' : spanIn R {f | ∃ R'' ∈ V, Dominates R R'' ∧ f ∈ J R''} = spanIn R {g} := hg
  have hgR : g ∈ R := SeparatedCenters.mem_of_pullback_eq_spanIn_singleton hsub hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨A, hA, hR0A, hAV⟩ := hVW.2 R0 hR0
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hJS⟩ := hJQ.1 A hA hAV
    have hfJ : f ∈ J R0 := by rw [hJS R0 hR0A]; exact Submodule.subset_span hfS
    have h1 : f ∈ spanIn R {(0 : K)} := by rw [← hg']; exact Submodule.subset_span ⟨R0, hR0, hd, hfJ⟩
    obtain ⟨r, hr⟩ := SeparatedCenters.mem_spanIn_singleton.1 h1
    rw [mul_zero] at hr
    exact hf0 hr.symm
  have hgm : g ∈ boundaryMonoid (frameBoundaryIdeal F) R := by
    refine ⟨hgR, hg0, ?_⟩
    show spanIn R {f | ∃ Rx ∈ F.X, Dominates R Rx ∧ f ∈ F.π Rx} ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {g}
    apply SeparatedCenters.spanIn_subset_radicalIn hgR
    rintro f ⟨Rx, hRx, hdx, hf⟩
    obtain ⟨J0, -, hWeq⟩ := hWm
    have hR0W : R0 ∈ normalizedBlowup F.X J0 := hWeq ▸ hVW.1 hR0
    obtain ⟨Rx0, hRx0, -, -, -, -, -, -, hd0⟩ := hR0W
    have c1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P Rx := UntiltFieldNorm.isCenter_of_dominates hsg.1 hdx
    have c2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P Rx0 := UntiltFieldNorm.isCenter_of_dominates (UntiltFieldNorm.isCenter_of_dominates hsg.1 hd) hd0
    obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy (SeparatedCenters.isSeparated_of_subset_isNormalVariety F.var subset_rfl) P hRx hRx0 c1 c2
    have hfpull : f ∈ pullback F.X F.π R0 := Submodule.subset_span ⟨Rx, hRx, hd0, hf⟩
    obtain ⟨hfR0, n, hn⟩ := hJQ.2.2 R0 hR0 hfpull
    refine ⟨hd.1 hfR0, n, ?_⟩
    exact SeparatedCenters.spanIn_subset_spanIn_of_le hd.1 (fun y hy => by rw [← hg']; exact Submodule.subset_span ⟨R0, hR0, hd, hy⟩) hn
  rw [eP, eQ, hmono g hgm]

end LogBlowupTower
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
universe u

namespace LogBlowupTower
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.untiltIdealNorm_eq_sSup_seminorm_monomial {π mm : IdealSheaf Λ K} {V : PointSpace Λ K} (hsep : SeparatedCenters.IsSeparated V) (hsub : ∀ R ∈ V, mm R ⊆ R)
    {X : UntiltPoint Vp Λ K tb} {R : Subalgebra Λ K} (hR : R ∈ V) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R) (hmono : IsMonomialIdealAt π mm R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V mm X = sSup {t | ∃ m ∈ mm R ∩ boundaryMonoid π R, t = X.seminorm m} := by
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hset : {t | ∃ R' ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R' ∧ ∃ f ∈ mm R', t = X.seminorm f} = {t | ∃ f ∈ mm R, t = X.seminorm f} := by
    ext t
    constructor
    · rintro ⟨R', hR', hc', f, hf, rfl⟩
      obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy hsep X hR' hR hc' hc
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨R, hR, hc, f, hf, rfl⟩
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  rw [hset]
  have hbM : BddAbove {t | ∃ m ∈ mm R ∩ boundaryMonoid π R, t = X.seminorm m} := by
    refine ⟨1, ?_⟩
    rintro t ⟨m, hm, rfl⟩
    exact (hc.2 m (hsub R hR hm.1)).1
  have hbS : BddAbove {t | ∃ f ∈ mm R, t = X.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨f, hf, rfl⟩
    exact (hc.2 f (hsub R hR hf)).1
  have h0M : 0 ≤ sSup {t | ∃ m ∈ mm R ∩ boundaryMonoid π R, t = X.seminorm m} :=
    Real.sSup_nonneg (by rintro t ⟨m, -, rfl⟩; exact valuation_nonneg X m)
  have hgens : mm R ∩ boundaryMonoid π R ⊆ (R : Set K) := fun x hx => hsub R hR hx.1
  refine le_antisymm (Real.sSup_le ?_ h0M) (Real.sSup_le ?_ (Real.sSup_nonneg ?_))
  · rintro t ⟨f, hf, rfl⟩
    have hf' : f ∈ spanIn R (mm R ∩ boundaryMonoid π R) := by rw [← hmono]; exact hf
    clear hf
    unfold spanIn at hf'
    induction hf' using Submodule.span_induction with
    | mem y hy => exact le_csSup hbM ⟨y, hy, rfl⟩
    | zero => rw [UntiltFieldNorm.seminorm_zero hCy X]; exact h0M
    | add y z hy hz ihy ihz =>
        exact le_trans (valuation_add_le_max hCy X (hc.1 (SeparatedCenters.mem_of_mem_spanIn hgens hy))
          (hc.1 (SeparatedCenters.mem_of_mem_spanIn hgens hz))) (max_le ihy ihz)
    | smul r y hy ihy =>
        rw [Subalgebra.smul_def, smul_eq_mul, valuation_mul hCy X (hc.1 r.2) (hc.1 (SeparatedCenters.mem_of_mem_spanIn hgens hy))]
        exact le_trans (mul_le_of_le_one_left (valuation_nonneg X y) (hc.2 r r.2).1) ihy
  · rintro t ⟨m, hm, rfl⟩
    exact le_csSup hbS ⟨m, hm.1, rfl⟩
  · rintro t ⟨f, -, rfl⟩; exact valuation_nonneg X f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogBlowupTower.untiltIdealNorm_eq_of_isMonomialIdealAt_of_inUnitBall {π mm : IdealSheaf Λ K} {V : PointSpace Λ K} (hsep : SeparatedCenters.IsSeparated V) (hsub : ∀ R ∈ V, mm R ⊆ R)
    (hmono : ∀ R ∈ V, IsMonomialIdealAt π mm R) {P Q : UntiltPoint Vp Λ K tb} (hPQ : InUnitBall π V P Q) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V mm Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V mm P := by
  obtain ⟨R, hR, hb⟩ := hPQ
  rw [untiltIdealNorm_eq_sSup_seminorm_monomial hsep hsub hR hb.1.2.1 (hmono R hR), untiltIdealNorm_eq_sSup_seminorm_monomial hsep hsub hR hb.1.1 (hmono R hR)]
  congr 1
  ext x
  exact ⟨fun ⟨m, hmm, e⟩ => ⟨m, hmm, e.trans (seminorm_boundaryMonoid_eq_of_inIntrinsicUnitBall hb m hmm.2)⟩,
    fun ⟨m, hmm, e⟩ => ⟨m, hmm, e.trans (seminorm_boundaryMonoid_eq_of_inIntrinsicUnitBall hb m hmm.2).symm⟩⟩

end LogBlowupTower
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
