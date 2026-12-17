import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.PointsDescend
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.pointsDescend_of (p : ℕ) [Fact p.Prime] (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.PointsDescend.{u} p := by
  intro s s' X X' ν hπ O _ _ _ Vp hAC hSF χ L γ hχ j hj
  have hdist := hj.2
  have hst : χ.IsStrict X'.π X'.B :=
    ⟨hχ.2.2.2.2.1, fun n => ⟨L n, (hχ.2.2.2.2.2.2.2 n).1, (hχ.2.2.2.2.2.2.2 n).2⟩⟩
  obtain ⟨x, hsp, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ X'.π X'.B hst j hj
  have hz : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ν).base x ∈ (X.π.support : Set X.V) := by
    rw [hπ, Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨χV, LV, γV, hχV, hoi, hzr, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hSC s X ⊤ _ trivial hz
  haveI := hoi
  have hrange : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ν).base ⊆ Set.range χV.c.base := by
    rintro _ ⟨y, rfl⟩
    exact ((hsp y).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ν).continuous).mem_open χV.c.isOpenEmbedding.isOpen_range hzr
  have hf : IsOpenImmersion.lift χV.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ν) hrange ≫ χV.c = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ν :=
    IsOpenImmersion.lift_fac _ _ _
  set η := (Spec.preimage (IsOpenImmersion.lift χV.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ν) hrange)).hom with hη
  have hfη : Spec.map (CommRingCat.ofHom η) = IsOpenImmersion.lift χV.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ν) hrange := by
    rw [hη, CommRingCat.ofHom_hom, Spec.map_preimage]
  rw [← hfη] at hf
  have hspan : Ideal.span {η (Ideal.Quotient.mk _ (∏ i, χV.C.coord i ^ χV.C.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j (∏ i, χ.C.coord i ^ χ.C.α i))} := by
    have e1 := congrArg (fun g => X.π.comap g) hf
    simp only [Scheme.IdealSheafData.comap_comp] at e1
    rw [← hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, Scheme.IdealSheafData.comap_comp,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span X'.π χ hχ.2.2.2.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span X.π χV hχV.2.2.2.2.1,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton] at e1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η (Ideal.Quotient.mk _ (∏ i, χV.C.coord i ^ χV.C.α i)))
  obtain ⟨τ₀, hτ, hne0, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  have hua : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_of_span_eq Vp _ hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, hτ]
  have hpos : 0 < Vp.v (∏ i, τ₀ i ^ χ.C.α i) :=
    pos_iff_ne_zero.2 fun h0 => hne0 (Vp.eq_zero _ h0)
  obtain ⟨jV, hjV, hspV, hmod⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p X.V χV O Vp hAC hSF (j (χ.C.equation p)) hdist η
    ⟨a, ha, by rw [hua]; exact hpos, by rw [hua]; exact hlt⟩
  refine ⟨χV, LV, γV, jV, hχV, hoi, hjV, hspV.symm, ?_⟩
  rw [← hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq χV jV, ← Category.assoc, ← Spec.map_comp]
  congr 1
  refine congrArg Spec.map ?_
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext s
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk]
  rw [← hmod s]
  simp [Ideal.quotEquivOfEq_mk]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.PointsDescend
