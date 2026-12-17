import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.ImagePointsOnCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.MovesThroughChartPoints
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_chart_untilt_point_through (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {Y : Scheme.{u}} (π : Y.IdealSheafData)
    (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (u : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ Y)
    (x : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ}))) (hsp : ∀ y, y ⤳ x)
    (χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χ₀.c] (hx : u.base x ∈ Set.range χ₀.c.base)
    (h₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ₀.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ χ₀.C.α i)} : Set _))
    (b : WittVector p O ⧸ Ideal.span {ξ}) (hb : π.comap u = _root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {b}))
    (hb0 : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ b) (hb1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ b < 1) :
    ∃ j₀ : χ₀.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₀ j₀ ∧ ∃ h : Ideal.span {j₀ (χ₀.C.equation p)} = Ideal.span {ξ},
      Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₀ j₀ = u := by
  have hrange : Set.range u.base ⊆ Set.range χ₀.c.base := by
    rintro _ ⟨y, rfl⟩
    exact ((hsp y).map u.base.hom.continuous).mem_open (IsOpenImmersion.isOpen_range χ₀.c) hx
  set l := IsOpenImmersion.lift χ₀.c u hrange with hl
  have hfac : l ≫ χ₀.c = u := IsOpenImmersion.lift_fac _ _ _
  set η₀ := (Spec.preimage l).hom with hη₀
  have hP : Spec.map (CommRingCat.ofHom η₀) ≫ χ₀.c = u := by
    rw [hη₀, CommRingCat.ofHom_hom, Spec.map_preimage, hfac]
  have hspan : Ideal.span {η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i))} = Ideal.span {b} := by
    have hc := congrArg (fun g => π.comap g) hP
    simp only [Scheme.IdealSheafData.comap_comp] at hc
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.comap_eq_specIdealSheaf_span π χ₀ h₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, Ideal.map_span, Set.image_singleton, hb] at hc
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.specIdealSheaf_injective hc
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η₀ (Ideal.Quotient.mk _ (∏ i, χ₀.C.coord i ^ χ₀.C.α i)))
  have hna : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ b := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_of_span_eq Vp _ hspan]
  obtain ⟨j₀, hCh₀, hsp₀, hj₀⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p Y χ₀ O Vp hAC hSF ξ hξ η₀ ⟨a, ha, hna ▸ hb0, hna ▸ hb1⟩
  refine ⟨j₀, hCh₀, hsp₀, ?_⟩
  have hring : (Ideal.quotEquivOfEq hsp₀).toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ₀ j₀) = η₀ := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun s => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk,
      Ideal.quotEquivOfEq_mk]
    exact hj₀ s
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hring, hP]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.isImage_of_sameUntiltPoint_right {W V : Scheme.{u}} {ρ : W ⟶ V} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p} {j : χ.S →+* WittVector p O}
    {χ₀ χa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j₀ : χ₀.S →+* WittVector p O} {ja : χa.S →+* WittVector p O}
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ j χ₀ j₀) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₀ χa j₀ ja) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ j χa ja := by
  obtain ⟨h₁, e₁⟩ := h1
  obtain ⟨h₂, e₂⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_iff χ₀ χa j₀ ja).1 h2
  refine ⟨h₁.trans h₂, ?_⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.spec_map_quotEquivOfEq_comp h₁ h₂, Category.assoc, e₁, e₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.isImage_of_sameUntiltPoint_left {W V : Scheme.{u}} {ρ : W ⟶ V} {χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p} {j₁ : χ₁.S →+* WittVector p O}
    {j₂ : χ₂.S →+* WittVector p O} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {j : χ.S →+* WittVector p O}
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₂ χ₁ j₂ j₁) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ₂ j₂ χ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ₁ j₁ χ j :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isImagePoint_of_isSamePoint ρ h1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltNorm_congr_span (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  show x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) ↔
    x ∈ Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O))
  rw [show ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) = insert (WittVector.teichmuller p c) {ξ} from rfl,
    show ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) = insert (WittVector.teichmuller p c) {ξ'} from rfl,
    Ideal.span_insert, Ideal.span_insert, h]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.MovesThroughChartPoints
