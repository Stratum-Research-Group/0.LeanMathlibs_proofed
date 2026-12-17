import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ChartSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.GermsToFunctionField
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.preimage_chartImage_eq_univ {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [hoi : IsOpenImmersion χ.c] (j : χ.S →+* WittVector p O)
    {ξ : WittVector p O} (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) :
    (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) ⁻¹ᵁ (χ.c ''ᵁ ⊤) = ⊤ := by
  ext z
  simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  show _ ∈ ((χ.c ''ᵁ ⊤ : V.Opens) : Set V)
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.coe_opensRange]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
  simp only [Scheme.Hom.comp_base, TopCat.comp_app]
  exact ⟨_, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.appIso_inv_comp_appLE {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) [IsOpenImmersion g]
    (e : (⊤ : A.Opens) ≤ (f ≫ g) ⁻¹ᵁ (g ''ᵁ ⊤)) :
    (g.appIso ⊤).inv ≫ (f ≫ g).appLE (g ''ᵁ ⊤) ⊤ e = f.appTop := by
  have e1 : (⊤ : B.Opens) ≤ g ⁻¹ᵁ (g ''ᵁ ⊤) := by rw [Scheme.Hom.preimage_image_eq]
  have e2 : (⊤ : A.Opens) ≤ f ⁻¹ᵁ ⊤ := le_top
  have h := (Scheme.Hom.appLE_comp_appLE f g (g ''ᵁ ⊤) ⊤ ⊤ e1 e2).symm
  rw [h, ← Category.assoc, Scheme.Hom.appIso_inv_appLE, Scheme.Hom.map_appLE]
  exact Scheme.Hom.appLE_eq_app f (U := ⊤)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.sectionValue_chartSection {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [hoi : IsOpenImmersion χ.c] (j : χ.S →+* WittVector p O)
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) (x : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) (χ.c ''ᵁ ⊤)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.preimage_chartImage_eq_univ χ j h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.chartSection χ hoi x) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) (Ideal.Quotient.mk (Ideal.span {ξ}) (j x)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue
  congr 1
  set E := CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom
  set Q := CommRingCat.ofHom (Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))))
  have hg : Spec.map E ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j = (Spec.map E ≫ Spec.map Q) ≫ χ.c := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint; rw [Category.assoc]
  have key : (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv ≫ (χ.c.appIso ⊤).inv ≫
      (Spec.map E ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).app (χ.c ''ᵁ ⊤) ≫
      (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ}))).presheaf.map (homOfLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.preimage_chartImage_eq_univ χ j h).ge).op ≫
      (Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ}))).hom = Q ≫ E := by
    have h1 : (Spec.map E ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).app (χ.c ''ᵁ ⊤) ≫
        (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ}))).presheaf.map (homOfLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.preimage_chartImage_eq_univ χ j h).ge).op =
        (Spec.map E ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).appLE (χ.c ''ᵁ ⊤) ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.preimage_chartImage_eq_univ χ j h).ge := rfl
    have hcong : ∀ {X Y : Scheme.{u}} (f g : X ⟶ Y) (hfg : f = g) (U : Y.Opens) (W : X.Opens) (e : W ≤ f ⁻¹ᵁ U)
        (e' : W ≤ g ⁻¹ᵁ U), f.appLE U W e = g.appLE U W e' := by
      intro X Y f g hfg U W e e'; subst hfg; rfl
    have e' : (⊤ : (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ}))).Opens) ≤
        ((Spec.map E ≫ Spec.map Q) ≫ χ.c) ⁻¹ᵁ χ.c ''ᵁ ⊤ := by
      rw [← hg]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.preimage_chartImage_eq_univ χ j h).ge
    have h4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.appIso_inv_comp_appLE (Spec.map E ≫ Spec.map Q) χ.c e'
    rw [reassoc_of% h1, hcong _ _ hg _ _ _ e', ← Category.assoc (χ.c.appIso ⊤).inv, h4, ← Spec.map_comp,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have := congrArg (fun f => f.hom (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) x)) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.chartSection, this]
  simp [E, Q, Ideal.quotEquivOfEq_mk, Ideal.quotientMap_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField_eq {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) [hoi : IsOpenImmersion χ.c]
    (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) (x : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M (χ.c ''ᵁ ⊤) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.chartSection χ hoi x) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField_realizes {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) [hoi : IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc)
    (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (j : χ.S →+* WittVector p O)
    (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart M P χ j) (x : χ.S) :
    ∃ h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen x ∈ P.R, P.η ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.germToField M χ hoi hgen x, h⟩ =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (Ideal.Quotient.mk (Ideal.span {P.ξ}) (j x)) := by
  obtain ⟨hs, h1, -⟩ := hR
  obtain ⟨h, e⟩ := h1 (χ.c ''ᵁ ⊤) hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.preimage_chartImage_eq_univ χ j hs) hgen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.chartSection χ hoi x)
  exact ⟨h, e.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.sectionValue_chartSection χ j Vp hs x)⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.GermsToFunctionField
