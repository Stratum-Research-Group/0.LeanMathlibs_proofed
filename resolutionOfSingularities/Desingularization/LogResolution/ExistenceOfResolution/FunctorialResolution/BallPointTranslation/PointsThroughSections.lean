import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.BallPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.StrictChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.IntegralClosurePowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.StrictImages
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.PointsThroughSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.exists_chart_point_through_section {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) {B : Scheme.{u}} (πB : B.IdealSheafData)
    (ρ : X.V ⟶ B) (hπ : X.π = πB.comap ρ) {ι' : Type} (BB : ι' → Set B)
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p) (j : χ.S →+* WittVector p O)
    (hχ : χ.IsStrict πB BB) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (σ : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ X.V) (hσ : σ ≫ ρ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j)
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) {Lc : Fin s → Finset (Fin χ'.n)} {γ : Fin χ'.n → ℕ} (hχ' : χ'.IsStrictWithColours X Lc γ)
    (hzr : ∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})))) →
      σ.base x ∈ Set.range χ'.c.base) :
    ∃ j' : χ'.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ χ' j' χ j := by
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hj.2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp (j (χ.C.equation p)) hξ
  have hzr0 := hzr (IsLocalRing.closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (χ.C.equation p))))
    (IsLocalRing.isClosed_singleton_closedPoint _)
  obtain ⟨η, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.etale_maps_lift_untilt_points O Vp hAC hF (j (χ.C.equation p)) hξ X.V _ χ'.c χ'.et σ
    (IsLocalRing.closedPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (χ.C.equation p)))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.mem_maximalIdeal_iff Vp (j (χ.C.equation p)) hξ) hzr0
  have hdom : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (χ.C.equation p))) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp _ hξ).2.1
  have hgen : Ideal.span {η (Ideal.Quotient.mk _ (∏ i, χ'.C.coord i ^ χ'.C.α i))} =
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))} := by
    obtain ⟨I', hI'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (X.π.comap χ'.c)
    have hI'e : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ i, χ'.C.coord i ^ χ'.C.α i)} = I' := by
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf I'
      rw [← hI', hχ'.2.2.2.2.1] at h
      exact SetLike.coe_injective h
    obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (πB.comap χ.c)
    have hIe : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} = I := by
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf I
      rw [← hI, hχ.1] at h
      exact SetLike.coe_injective h
    have h1 : X.π.comap σ = _root_.Desingularization.Blowup.specIdealSheaf (I'.map η) := by
      rw [← hη, Scheme.IdealSheafData.comap_comp, hI', _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
    have h2 : X.π.comap σ = _root_.Desingularization.Blowup.specIdealSheaf (I.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) := by
      rw [hπ, ← Scheme.IdealSheafData.comap_comp, hσ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, Scheme.IdealSheafData.comap_comp, hI,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap]
    have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective (h1.symm.trans h2)
    rw [← hI'e, ← hIe, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at h3
    exact h3
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton).mp hgen
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η (Ideal.Quotient.mk _ (∏ i, χ'.C.coord i ^ χ'.C.α i)))
  obtain ⟨τ₀, hτ, hτ0, hτ1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  have hna : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
    have hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i))) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp (j (χ.C.equation p)) (η (Ideal.Quotient.mk _ (∏ i, χ'.C.coord i ^ χ'.C.α i))) := by
      rw [← hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.quotientNorm_mul Vp (j (χ.C.equation p)) hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_one_of_isUnit Vp (j (χ.C.equation p)) hξ _ u.isUnit, mul_one]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ha, ← hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, hτ]
  obtain ⟨j', hj', hspan, hcong⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p X.V χ' O Vp hAC hF (j (χ.C.equation p)) hξ η
    ⟨a, ha, by rw [hna]; exact_mod_cast pos_iff_ne_zero.mpr fun h => hτ0 (Vp.eq_zero _ h),
      by rw [hna]; exact_mod_cast hτ1⟩
  have hfac : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hspan).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' = σ := by
    rw [← hη, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext1
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    rw [← hcong s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk]
    rfl
  refine ⟨j', hj', hspan, ?_⟩
  rw [← Category.assoc, hfac, hσ]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.PointsThroughSections
