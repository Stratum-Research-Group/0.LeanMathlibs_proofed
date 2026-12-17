import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ValuationLiftHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.ChartLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubePointLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallCenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace UntiltPointRestrictionToBase
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.isUnitIn_top_iff {x : L} : IsUnitIn (⊤ : Subalgebra k L) x ↔ x ≠ 0 :=
  ⟨fun h => h.2.1, fun h => ⟨Algebra.mem_top, h, Algebra.mem_top⟩⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.untiltPointOfFieldMap (ξ : WittVector p O) (hξ : IsDistinguished Vp ξ) (hD : IsDomain (UntiltRing Vp ξ)) (η : L →+* UntiltField Vp ξ)
    (hadm : ∀ i, untiltFieldNorm Vp ξ (η (algebraMap k L (t i))) < 1) (hb : ∀ c : k, untiltFieldNorm Vp ξ (η (algebraMap k L c)) ≤ 1) :
    UntiltPoint Vp k L t where
  ξ := ξ
  dist := hξ
  R := ⊤
  η := η.comp (⊤ : Subalgebra k L).val.toRingHom
  ker x := by
    have := hD
    rw [isUnitIn_top_iff, not_not]
    change η (x : L) = 0 ↔ (x : L) = 0
    exact map_eq_zero_iff η η.injective
  adm := hadm
  bdd := hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.untiltPointOfFieldMap_seminorm (ξ : WittVector p O) (hξ : IsDistinguished Vp ξ) (hD : IsDomain (UntiltRing Vp ξ)) (η : L →+* UntiltField Vp ξ)
    (hadm : ∀ i, untiltFieldNorm Vp ξ (η (algebraMap k L (t i))) < 1) (hb : ∀ c : k, untiltFieldNorm Vp ξ (η (algebraMap k L c)) ≤ 1) (f : L) :
    (untiltPointOfFieldMap ξ hξ hD η hadm hb).seminorm f = (untiltFieldNorm Vp ξ (η f) : ℝ) := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (show f ∈ (untiltPointOfFieldMap ξ hξ hD η hadm hb).R from Algebra.mem_top)]
  rfl

end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.localizationAt_bot {A : Subalgebra k L} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) : localizationAt A ⊥ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  have h1 : a ∈ localizationAt A ⊥ := Algebra.subset_adjoin (Or.inl ha)
  have h2 : b⁻¹ ∈ localizationAt A ⊥ := by
    refine Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, ?_, rfl⟩)
    rw [Ideal.mem_bot]
    intro h
    exact hb0 (congrArg Subtype.val h)
  rw [div_eq_mul_inv]
  exact mul_mem h1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.exists_isNormalAffineChart_spec_subset {W : PointSpace k L} (hW : IsNormalVariety W) :
    ∃ A : Subalgebra k L, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hch, hWs⟩, -⟩ := hW
  refine ⟨A, hch A hA, ?_⟩
  rw [hWs]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.top_mem_of_isNormalVariety {W : PointSpace k L} (hW : IsNormalVariety W) : (⊤ : Subalgebra k L) ∈ W := by
  obtain ⟨A, hA, hAW⟩ := exists_isNormalAffineChart_spec_subset hW
  exact hAW ⟨⊥, Ideal.isPrime_bot, (localizationAt_bot hA).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.one_mem_top_of_isCoherentIdeal {W : PointSpace k L} (hW : IsNormalVariety W) {J : IdealSheaf k L} (hJ : IsCoherentIdeal W J) :
    (1 : L) ∈ J ⊤ := by
  obtain ⟨A, hA, hAW⟩ := exists_isNormalAffineChart_spec_subset hW
  obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hJS⟩ := hJ A hA hAW
  rw [hJS ⊤ ⟨⊥, Ideal.isPrime_bot, (localizationAt_bot hA).symm⟩]
  have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra k L) S)
    (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k L)) (Submodule.subset_span hfS)
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  change f⁻¹ * f ∈ _ at h
  rw [inv_mul_cancel₀ hf0] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.idealNorm_congr {W : PointSpace k L} {J : IdealSheaf k L} {w₁ w₂ : LocalSeminorm k L} (hR : w₁.R = w₂.R)
    (hv : ∀ f, w₁.v f = w₂.v f) : idealNorm W J w₁ = idealNorm W J w₂ := by
  unfold idealNorm LocalSeminorm.IsCentredAt
  simp only [hR, hv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.idealNorm_toLocalSeminorm (hC : UntiltFieldIsValued Vp) (W : PointSpace k L) (J : IdealSheaf k L) (P : UntiltPoint Vp k L t) :
    idealNorm W J (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hC P) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.seminorm_eq_of_isTiltAt (hC : UntiltFieldIsValued Vp) {P : UntiltPoint Vp k L t} {x : L} {c : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsTiltAt P x c) :
    P.seminorm x = (Vp.v c : ℝ) := by
  obtain ⟨hx, e⟩ := h
  unfold UntiltPoint.seminorm
  rw [dif_pos hx, e, (hC P.ξ P.dist).2.2.2.2.2.1, (hC P.ξ P.dist).1, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist).1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.seminorm_le_of_mem_of_isChartLift (hC : UntiltFieldIsValued Vp) {X : PointSpace k L} (hX : IsNormalVariety X) {π : IdealSheaf k L} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π X)
    {P : UntiltPoint Vp k L t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k L) P j τ)
    {R : Subalgebra k L} (hR : R ∈ X) (hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) {f : L} (hf : f ∈ π R) :
    P.seminorm f ≤ (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
  obtain ⟨R₁, hR₁, hc₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_isCenter_mem_spec_of_isChartLift hC c hL
  have hm : (((∏ i, c.xA i ^ c.C.α i : c.A)) : L) ∈ P.R := (hL.1 _ (∏ i, c.xA i ^ c.C.α i).2).1
  have hmv : P.seminorm (((∏ i, c.xA i ^ c.C.α i : c.A)) : L) = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_coordinate_monomial_eq hC hL
  have e : R = R₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.eq_of_isCenter_of_isCenter hC hX P hR (c.sub hR₁) hcR hc₁
  subst e
  rw [c.pi R hR₁] at hf
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_le_of_mem_spanIn hC P hc₁.1 (fun f hf => (hc₁.2 f hf).1) (by rintro x rfl; exact hm)
    (NNReal.coe_nonneg _) (by rintro x rfl; exact hmv.le) f hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.untiltIdealNorm_eq_of_isChartLift (hC : UntiltFieldIsValued Vp) {X : PointSpace k L} (hX : IsNormalVariety X) {π : IdealSheaf k L} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π X)
    {P : UntiltPoint Vp k L t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k L) P j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X π P = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
  obtain ⟨R₁, hR₁, hc₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_isCenter_mem_spec_of_isChartLift hC c hL
  have hmv : P.seminorm (((∏ i, c.xA i ^ c.C.α i : c.A)) : L) = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_coordinate_monomial_eq hC hL
  have hub : ∀ y ∈ {y | ∃ R ∈ X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ π R, y = P.seminorm f},
      y ≤ (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
    rintro y ⟨R, hR, hcR, f, hf, rfl⟩
    exact seminorm_le_of_mem_of_isChartLift hC hX c hL hR hcR hf
  refine le_antisymm (Real.sSup_le hub (NNReal.coe_nonneg _)) (le_csSup ⟨_, hub⟩ ?_)
  refine ⟨R₁, c.sub hR₁, hc₁, _, ?_, hmv.symm⟩
  rw [c.pi R₁ hR₁]
  exact Submodule.subset_span rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.v_eq_one_of_v_sub_one_lt_one {c : O} (hc : Vp.v (c - 1) < 1) : Vp.v c = 1 := by
  have := Valuation.map_add_eq_of_lt_right Vp.v (x := c - 1) (y := 1) (by rw [map_one]; exact hc)
  rwa [sub_add_cancel, map_one] at this

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.comapBase_top : comapBase (K := K) (⊤ : Subalgebra k K') = ⊤ := by
  ext x; simp [comapBase]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.isUnitIn_comapBase_iff {R : Subalgebra k K'} {x : K} : IsUnitIn (comapBase R) x ↔ IsUnitIn R (algebraMap K K' x) := by
  unfold IsUnitIn comapBase
  simp only [Subalgebra.mem_comap, IsScalarTower.coe_toAlgHom', map_inv₀, ne_eq,
    map_eq_zero_iff _ (algebraMap K K').injective]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.restrictUntiltPoint (P : UntiltPoint Vp k K' t) : UntiltPoint Vp k K t where
  ξ := P.ξ
  dist := P.dist
  R := comapBase P.R
  η := P.η.comp (((IsScalarTower.toAlgHom k K K').comp (comapBase P.R).val).codRestrict P.R (fun x => x.2)).toRingHom
  ker x := by
    rw [isUnitIn_comapBase_iff]
    exact P.ker _
  adm i := by
    have := P.adm i
    rwa [← (((IsScalarTower.toAlgHom k K K').comp (comapBase P.R).val).codRestrict P.R (fun x => x.2)).commutes] at this
  bdd c := by
    have := P.bdd c
    rwa [← (((IsScalarTower.toAlgHom k K K').comp (comapBase P.R).val).codRestrict P.R (fun x => x.2)).commutes] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.restrictUntiltPoint_seminorm (P : UntiltPoint Vp k K' t) (f : K) : (restrictUntiltPoint (K := K) P).seminorm f = P.seminorm (algebraMap K K' f) := by
  unfold UntiltPoint.seminorm
  by_cases h : f ∈ (restrictUntiltPoint (K := K) P).R
  · rw [dif_pos h, dif_pos (show algebraMap K K' f ∈ P.R from h)]
    rfl
  · rw [dif_neg h, dif_neg (show algebraMap K K' f ∉ P.R from h)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.isChartLift_restrictUntiltPoint {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {P : UntiltPoint Vp k K' t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) (restrictUntiltPoint P) j τ := by
  refine ⟨fun a ha => ⟨(hL.1 a ha).1, ?_⟩, hL.2.1, fun a s hs => ?_⟩
  · rw [AlgHom.id_apply, restrictUntiltPoint_seminorm]; exact (hL.1 a ha).2
  · obtain ⟨h, e⟩ := hL.2.2 a s hs
    exact ⟨h, e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointRestrictionToBase.isCenter_restrictUntiltPoint_comapBase {P : UntiltPoint Vp k K' t} {R : Subalgebra k K'} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (restrictUntiltPoint (K := K) P) (comapBase R) := by
  refine ⟨fun x hx => c.1 hx, fun f hf => ?_⟩
  rw [restrictUntiltPoint_seminorm, isUnitIn_comapBase_iff]
  exact c.2 _ hf

end

end UntiltPointRestrictionToBase
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
