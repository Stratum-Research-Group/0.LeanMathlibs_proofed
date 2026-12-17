import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.PointsDescend
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartPointsOnOpens
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.exists_chart_point_on_open (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) {s : ℕ} (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ι : X'.V ⟶ X.V) [IsOpenImmersion ι]
    (hπ' : X'.π = X.π.comap ι) {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
    (hχ : χ.IsStrictWithColours X L γ) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j)
    (hr : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base ⊆ Set.range ι.base) :
    ∃ (χV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (LV : Fin s → Finset (Fin χV.n)) (γV : Fin χV.n → ℕ) (jV : χV.S →+* WittVector p O),
      χV.IsStrictWithColours X' LV γV ∧ IsOpenImmersion χV.c ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χV jV ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ι χV jV χ j := by
  have hdist := hj.2
  set l := IsOpenImmersion.lift ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) hr with hl0
  have hl : l ≫ ι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := IsOpenImmersion.lift_fac _ _ _
  have hst : χ.IsStrict X.π X.B :=
    ⟨hχ.2.2.2.2.1, fun n => ⟨L n, (hχ.2.2.2.2.2.2.2 n).1, (hχ.2.2.2.2.2.2.2 n).2⟩⟩
  obtain ⟨x, hsp, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ X.π X.B hst j hj
  have hz : l.base x ∈ (X'.π.support : Set X'.V) := by
    rw [hπ', Scheme.IdealSheafData.support_comap]
    show ι.base (l.base x) ∈ (X.π.support : Set X.V)
    rw [← Scheme.Hom.comp_apply, hl]
    exact hx
  obtain ⟨χV, LV, γV, hχV, hoi, hzr, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hSC s X' ⊤ _ trivial hz
  haveI := hoi
  have hrange : Set.range l.base ⊆ Set.range χV.c.base := by
    rintro _ ⟨y, rfl⟩
    exact ((hsp y).map l.continuous).mem_open χV.c.isOpenEmbedding.isOpen_range hzr
  have hf : IsOpenImmersion.lift χV.c l hrange ≫ χV.c = l := IsOpenImmersion.lift_fac _ _ _
  set η := (Spec.preimage (IsOpenImmersion.lift χV.c l hrange)).hom with hη
  have hfη : Spec.map (CommRingCat.ofHom η) = IsOpenImmersion.lift χV.c l hrange := by
    rw [hη, CommRingCat.ofHom_hom, Spec.map_preimage]
  rw [← hfη] at hf
  have eL : X'.π.comap l = X.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) := by
    rw [hπ', ← Scheme.IdealSheafData.comap_comp, hl]
  have hspan : Ideal.span {η (Ideal.Quotient.mk _ (∏ i, χV.C.coord i ^ χV.C.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j (∏ i, χ.C.coord i ^ χ.C.α i))} := by
    have e1 := congrArg (fun g => X'.π.comap g) hf
    simp only [Scheme.IdealSheafData.comap_comp] at e1
    rw [eL, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, Scheme.IdealSheafData.comap_comp,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span X.π χ hχ.2.2.2.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span X'.π χV hχV.2.2.2.2.1,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton] at e1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η (Ideal.Quotient.mk _ (∏ i, χV.C.coord i ^ χV.C.α i)))
  obtain ⟨τ₀, hτ, hne0, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  have hua : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) a = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_of_span_eq Vp _ hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, hτ]
  have hpos : 0 < Vp.v (∏ i, τ₀ i ^ χ.C.α i) :=
    pos_iff_ne_zero.2 fun h0 => hne0 (Vp.eq_zero _ h0)
  obtain ⟨jV, hjV, hspV, hmod⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p X'.V χV O Vp hAC hSF (j (χ.C.equation p)) hdist η
    ⟨a, ha, by rw [hua]; exact hpos, by rw [hua]; exact hlt⟩
  have hV : Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hspV.symm).toRingHom) ≫ l = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χV jV := by
    rw [← hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq χV jV, ← Category.assoc, ← Spec.map_comp]
    congr 1
    refine congrArg Spec.map ?_
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext s
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk]
    rw [← hmod s]
    simp [Ideal.quotEquivOfEq_mk]
  refine ⟨χV, LV, γV, jV, hχV, hoi, hjV, hspV, ?_⟩
  rw [← hV, Category.assoc, hl, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_rfl, Category.id_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartPointsOnOpens
