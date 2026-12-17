import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SeminormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricTorusFrameDescent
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
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
universe u

namespace MonomialNormOnUnitBall
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → Λ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.algebraMap_mem_boundaryMonoid_of_isCenter (hCy : UntiltFieldIsValued Vp) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1))
    (hπ : ∀ R' ∈ F₂.X, F₂.π R' = pullToExtension F.X (pullback F.X F.π) R') (X₂ : UntiltPoint Vp Λ K₂ tt) {R₂ : Subalgebra Λ K₂}
    {R RX : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X₂ R₂) (hle : R ≤ comapBase (K := K) R₂) (hRX : RX ∈ F.X)
    (hdX : Dominates R RX) (hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (restrict (K := K) X₂) R) {m : K} (hm : m ∈ boundaryMonoid (frameBoundaryIdeal F) R) :
    algebraMap K K₂ m ∈ boundaryMonoid (frameBoundaryIdeal F₂) R₂ := by
  have hmR₂ : algebraMap K K₂ m ∈ R₂ := hle hm.1
  refine ⟨hmR₂, (map_ne_zero _).2 hm.2.1, ?_⟩
  show spanIn R₂ {g | ∃ R₃ ∈ F₂.X, Dominates R₂ R₃ ∧ g ∈ F₂.π R₃} ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R₂ {algebraMap K K₂ m}
  apply SeparatedCenters.spanIn_subset_radicalIn hmR₂
  rintro g ⟨R₃, hR₃, hd₃, hg⟩
  rw [hπ R₃ hR₃] at hg
  refine SeparatedCenters.spanIn_subset_radicalIn hmR₂ (fun y hy => ?_)
    (SeparatedCenters.spanIn_subset_spanIn_of_le hd₃.1 (fun y hy => Submodule.subset_span hy) hg)
  obtain ⟨f, ⟨Ry, hRy, hdy, hf⟩, rfl⟩ := hy
  have c1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (restrict (K := K) X₂) Ry :=
    UntiltFieldNorm.isCenter_of_dominates (isCenter_restrict_comapBase (UntiltFieldNorm.isCenter_of_dominates hc hd₃)) hdy
  have c2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (restrict (K := K) X₂) RX := UntiltFieldNorm.isCenter_of_dominates hcR hdX
  obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy (SeparatedCenters.isSeparated_of_subset_isNormalVariety F.var subset_rfl) _ hRy hRX c1 c2
  have hfR : f ∈ frameBoundaryIdeal F R := by
    show f ∈ spanIn R {f | ∃ Rx ∈ F.X, Dominates R Rx ∧ f ∈ F.π Rx}
    refine SeparatedCenters.spanIn_subset_spanIn_of_le hdX.1 ?_ hf
    rintro f' ⟨Rx, hRx, hd', hf'⟩
    exact Submodule.subset_span ⟨Rx, hRx, dominates_trans hdX hd', hf'⟩
  obtain ⟨hfR', n, hn⟩ := hm.2.2 hfR
  obtain ⟨r, hr⟩ := SeparatedCenters.mem_spanIn_singleton.1 hn
  refine ⟨hle hfR', n, SeparatedCenters.mem_spanIn_singleton.2 ⟨⟨algebraMap K K₂ r, hle r.2⟩, ?_⟩⟩
  show algebraMap K K₂ r * algebraMap K K₂ m = (algebraMap K K₂ f) ^ n
  rw [← map_mul, ← map_pow, hr]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.untiltIdealNorm_pullToExtension (hCy : UntiltFieldIsValued Vp) {X0 : PointSpace Λ K} {V₀ : PointSpace Λ K₂} (hsep : SeparatedCenters.IsSeparated X0) {J : IdealSheaf Λ K}
    (hJsub : ∀ R ∈ X0, J R ⊆ R) (X₂ : UntiltPoint Vp Λ K₂ tt) {R' : Subalgebra Λ K₂} {R0 : Subalgebra Λ K}
    (hR' : R' ∈ V₀) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X₂ R') (hR0 : R0 ∈ X0) (hd : Dominates (comapBase (K := K) R') R0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₀ (pullToExtension X0 J) X₂ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X0 J (restrict (K := K) X₂) := by
  have hcX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (restrict (K := K) X₂) R0 := UntiltFieldNorm.isCenter_of_dominates (isCenter_restrict_comapBase hc) hd
  have bddB : BddAbove {t | ∃ R ∈ X0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (restrict (K := K) X₂) R ∧ ∃ f ∈ J R, t = (restrict (K := K) X₂).seminorm f} :=
    ⟨1, by rintro t ⟨R, hR, hcR, f, hf, rfl⟩; exact (hcR.2 f (hJsub R hR hf)).1⟩
  have gsub : ∀ R₁ : Subalgebra Λ K₂,
      (algebraMap K K₂) '' {f | ∃ R ∈ X0, Dominates (comapBase (K := K) R₁) R ∧ f ∈ J R} ⊆ (R₁ : Set K₂) := by
    rintro R₁ y ⟨f, ⟨R, hR, hdR, hf⟩, rfl⟩; exact hdR.1 (hJsub R hR hf)
  have bddA : BddAbove {t | ∃ R ∈ V₀, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X₂ R ∧ ∃ f ∈ pullToExtension X0 J R, t = X₂.seminorm f} := ⟨1, by
    rintro t ⟨R, hR, hcR, f, hf, rfl⟩; exact (hcR.2 f (SeparatedCenters.mem_of_mem_spanIn (gsub R) hf)).1⟩
  apply le_antisymm
  · refine Real.sSup_le ?_ (untiltIdealNorm_nonneg X0 J _)
    rintro t ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
    refine v_le_of_mem_span hCy hc₁ (gsub R₁) (untiltIdealNorm_nonneg X0 J _) ?_ hf
    rintro y ⟨g, ⟨R, hR, hdR, hg⟩, rfl⟩
    rw [← restrict_seminorm]
    exact le_csSup bddB ⟨R, hR, UntiltFieldNorm.isCenter_of_dominates (isCenter_restrict_comapBase hc₁) hdR, g, hg, rfl⟩
  · refine Real.sSup_le ?_ (untiltIdealNorm_nonneg V₀ (pullToExtension X0 J) X₂)
    rintro t ⟨R, hR, hcR, f, hf, rfl⟩
    obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy hsep _ hR hR0 hcR hcX
    rw [restrict_seminorm]
    exact le_csSup bddA ⟨R', hR', hc, _, Submodule.subset_span ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩, rfl⟩

end MonomialNormOnUnitBall

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.constOnUnitBallOfRadiusTorsor {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Λ : Type u) [CommRing Λ] (Vp : PerfectCompleteValuation p O) {mt : ℕ} (tt : Fin mt → Λ) (hPt : ValuativePointProperties Λ) (hb : ChartAxioms Λ) (hgr : GradingProperties Λ)
    (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) :
    TorusFrameHypotheses.ConstOnUnitBallOfRadiusTorsor Λ Vp tt := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ V m₀ J w w₂ P₂ hr hRad hPrin hDom _ _ _ _ hJ hw _hw₂ hres hconst
    hP₂w₂ _hP₂V Q₂ hPQ₂
  classical
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hX := BaseRestriction.exists_chart_of_isNormalVariety F.var
  have hsepX : SeparatedCenters.IsSeparated F.X := SeparatedCenters.isSeparated_of_subset_isNormalVariety F.var subset_rfl
  have hJsub : ∀ R ∈ F.X, J R ⊆ R := SeparatedCenters.subset_of_isCoherentIdeal_of_chart_cover F.X J hJ.1 hX
  obtain ⟨⟨W, ⟨J0, hJ0, rfl⟩, hVW⟩, hVne, -, hVinv, -⟩ := hDom
  have hVX : ∀ R ∈ V, ∃ R0 ∈ F.X, Dominates R R0 := by
    intro R hR
    obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hVW.1 hR
    exact ⟨R0, hR0, hd⟩
  obtain ⟨R₂, hR₂V₀, hsg₂, ⟨ηP, ηQ, hηP, hηQ, ϖ, hϖ, n1, n2, n3⟩, hmono₂⟩ := hPQ₂
  have hR₂V₀' := hR₂V₀
  obtain ⟨R₂', hR₂', -, -, -, -, -, -, hd₂⟩ := hR₂V₀'
  have hpi := TorusTowerExtension.TorusGrading.pullToExtension_pullback_eq_frameBoundaryIdeal hb hgr hv hm hk hnf hI hN F F₂ hJ0 hPrin hVW hVne hVinv hr hRad hR₂'
  obtain ⟨A, m₁, m₂, hRadiusTorsor, hR₂'A⟩ := hR₂'
  have hAD : A ≤ comapBase (K := K) R₂ := fun a ha => (BaseRestriction.dominates_comapBase hd₂).1 (BaseRestriction.le_comapBase_of_mem_spec_torsorChart hR₂'A ha)
  have hcPD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (MonomialNormOnUnitBall.restrict (K := K) P₂) (comapBase (K := K) R₂) := MonomialNormOnUnitBall.isCenter_restrict_comapBase hsg₂.1
  have hcQD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (MonomialNormOnUnitBall.restrict (K := K) Q₂) (comapBase (K := K) R₂) := MonomialNormOnUnitBall.isCenter_restrict_comapBase hsg₂.2.1
  obtain ⟨R, hRA, hwR⟩ := hPt.cen_ex (w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm hCy (MonomialNormOnUnitBall.restrict (K := K) P₂)) (A := A)
    (fun a ha => hcPD.1 (hAD ha)) (fun f hf => (hcPD.2 f (hAD hf)).1)
  have hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (MonomialNormOnUnitBall.restrict (K := K) P₂) R := hwR
  have hRV : R ∈ V := hRadiusTorsor.2.2.1 hRA
  have hRle : R ≤ comapBase (K := K) R₂ := MonomialNormOnUnitBall.le_of_mem_spec_of_isCenter hRA hcR hcPD hAD
  have hdDR : Dominates (comapBase (K := K) R₂) R := MonomialNormOnUnitBall.dominates_of_isCenter_of_le hcR hcPD hRle
  have hcQR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (MonomialNormOnUnitBall.restrict (K := K) Q₂) R := UntiltFieldNorm.isCenter_of_dominates hcQD hdDR
  obtain ⟨RX, hRX, hdX⟩ := hVX R hRV
  have hPw : (MonomialNormOnUnitBall.restrict (K := K) P₂).LiesOver w := by
    refine ⟨?_, fun f => ?_⟩
    · show w.R = comapBase (K := K) P₂.R
      rw [hres.1, hP₂w₂.1]
    · rw [hres.2 f, hP₂w₂.2, MonomialNormOnUnitBall.restrict_seminorm]
  have hLt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π (MonomialNormOnUnitBall.restrict (K := K) P₂) < 1 := by
    rw [PointShadow.untiltIdealNorm_eq_idealNorm hPw, hw.2]; exact Real.exp_lt_one_iff.2 (by norm_num)
  have hPZ : MonomialNormOnUnitBall.restrict (K := K) P₂ ∈ boundaryPoints (Vp := Vp) (t := tt) F V := by
    refine ⟨⟨?_, ?_, ⟨R, hRV, hcR⟩, hLt⟩, hLt⟩
    · have := hw.1.1; rwa [hPw.1] at this
    · have := hw.1.2.1; rwa [hPw.1] at this
  have hIU : InUnitBall (frameBoundaryIdeal F) V (MonomialNormOnUnitBall.restrict (K := K) P₂) (MonomialNormOnUnitBall.restrict (K := K) Q₂) := by
    have hc' := MonomialNormOnUnitBall.isCenter_restrict_comapBase (K := K) (UntiltFieldNorm.isCenter_of_dominates hsg₂.1 hd₂)
    have hd' : Dominates (comapBase (K := K) R₂') R := MonomialNormOnUnitBall.dominates_of_isCenter_of_le hcR hc'
      (MonomialNormOnUnitBall.le_of_mem_spec_of_isCenter hRA hcR hc' fun a ha => BaseRestriction.le_comapBase_of_mem_spec_torsorChart hR₂'A ha)
    let ρ : R →+* R₂ := ((algebraMap K K₂).comp R.val.toRingHom).codRestrict R₂ fun x => hRle x.2
    have hρ : ∀ x ∈ Ideal.span {x : R | (x : K) ∈ frameBoundaryIdeal F R}, ρ x ∈ Ideal.span {x : R₂ | (x : K₂) ∈ frameBoundaryIdeal F₂ R₂} := by
      intro x hx
      refine (Ideal.span_le (I := Ideal.comap ρ (Ideal.span {x : R₂ | (x : K₂) ∈ frameBoundaryIdeal F₂ R₂}))).2
        (fun y hy => Ideal.mem_comap.2 (Ideal.subset_span ?_)) hx
      have h1 : algebraMap K K₂ y ∈ frameBoundaryIdeal F₂ R₂' := hpi ▸ Submodule.subset_span ⟨y, ⟨R, hRV, hd', hy⟩, rfl⟩
      refine SeparatedCenters.spanIn_subset_spanIn_of_le hd₂.1 ?_ h1
      rintro f' ⟨Rx, hRx, hdx, hf'⟩
      exact Submodule.subset_span ⟨Rx, hRx, BaseRestriction.dominates_trans hd₂ hdx, hf'⟩
    refine ⟨R, hRV, ⟨hcR, hcQR, fun f hP hQ hfR a ha => ?_⟩, ⟨ηP.comp ρ, ηQ.comp ρ, fun x h => hηP (ρ x) h,
      fun x h => hηQ (ρ x) h, ϖ, hϖ, fun x hx => n1 _ (hρ x hx), fun x hx => n2 _ (hρ x hx), fun a => n3 (ρ a)⟩,
      fun m hm hP hQ => ?_⟩
    · exact hsg₂.2.2 (algebraMap K K₂ f) hP hQ (hRle hfR) a ha
    · exact hmono₂ _ (MonomialNormOnUnitBall.algebraMap_mem_boundaryMonoid_of_isCenter hCy F F₂ hRad.2.2.2.1 P₂ hsg₂.1 hRle hRX hdX hcR hm) hP hQ
  have hEq := hconst _ hPw hPZ _ hIU
  have hdRX : Dominates (comapBase (K := K) R₂) RX := BaseRestriction.dominates_trans hdDR hdX
  rw [MonomialNormOnUnitBall.untiltIdealNorm_pullToExtension hCy hsepX hJsub Q₂ hR₂V₀ hsg₂.2.1 hRX hdRX,
    MonomialNormOnUnitBall.untiltIdealNorm_pullToExtension hCy hsepX hJsub P₂ hR₂V₀ hsg₂.1 hRX hdRX,
    ← MonomialNormOnUnitBall.untiltIdealNorm_pullback hCy hsepX hJsub hVX _ ⟨R, hRV, hcQR⟩,
    ← MonomialNormOnUnitBall.untiltIdealNorm_pullback hCy hsepX hJsub hVX _ ⟨R, hRV, hcR⟩]
  exact hEq

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
