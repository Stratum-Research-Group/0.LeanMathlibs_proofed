import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.RefinementConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleRefinement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_refinement_at_points (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleNeighborhoodLift.{u}) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomain.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleRefinementAtPoints.{u} p := by
  intro s X₁ X' f₁ hf₁ χ₁ L₁ γ₁ h₁ χ' L' γ' h' w' w₁ hz hw
  have := χ₁.et
  obtain ⟨q, hq1, hq2⟩ := Scheme.Pullback.exists_preimage_pullback (f := χ'.c ≫ f₁) (g := χ₁.c) w' w₁
    (by rw [Scheme.Hom.comp_apply, hw])
  obtain ⟨S₀, _, _, _, hS₀⟩ := hE χ'.S (χ'.C.equation p) _ (pullback.fst (χ'.c ≫ f₁) χ₁.c) inferInstance q
  obtain ⟨h₀, hh₀, ⟨wa, hwa⟩, hoi⟩ :=
    hS₀ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S₀).equation p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ' S₀) (Ideal.quotientMap_comp_mk _)
  have hwa' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S₀))).base wa = w' := by
    rw [← hh₀, Scheme.Hom.comp_apply, hwa, hq1]
  have hza : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ' S₀).c.base wa = χ'.c.base w' := by
    change (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S₀)) ≫ χ'.c).base wa = _
    rw [Scheme.Hom.comp_apply, hwa']
  obtain ⟨h, w₂, hw₂, hoi₂, hd1, hd2⟩ := hD s X' χ' L' γ' h' S₀ wa (by rw [hza]; exact hz)
  have hspec : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h))) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S₀ (Localization.Away h))) ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S₀)) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_comp_localizationQuotientMap χ' S₀ (Localization.Away h), CommRingCat.ofHom_comp, Spec.map_comp]
  have hpt : ∀ x, (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h)))).base x =
      (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S₀))).base
        ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S₀ (Localization.Away h)))).base x) := fun x => by
    rw [hspec]; rfl
  have hφ : Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S₀ (Localization.Away h)).comp
      (Spec.preimage (h₀ ≫ pullback.snd (χ'.c ≫ f₁) χ₁.c)).hom)) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S₀ (Localization.Away h))) ≫ (h₀ ≫ pullback.snd (χ'.c ≫ f₁) χ₁.c) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨f, hf⟩ := h'.2.2.1
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ' (Localization.Away h), L', γ', w₂,
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S₀ (Localization.Away h)).comp (Spec.preimage (h₀ ≫ pullback.snd _ _)).hom,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_isStrict X' χ' L' γ' h' (Localization.Away h) hd1 hd2
      ⟨(algebraMap χ'.S (Localization.Away h)).comp f, RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) hf⟩,
    fun o1 o2 => ?_, ?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_over X' χ' L' (Localization.Away h) w₂ w' ((hpt w₂).trans (by rw [hw₂, hwa']))⟩
  · have : IsOpenImmersion (pullback.fst (χ'.c ≫ f₁) χ₁.c) := inferInstance
    have := hoi this
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h))) ≫ χ'.c)
    rw [hspec]
    infer_instance
  · have key : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h))) ≫ χ'.c) ≫ f₁ =
        Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S₀ (Localization.Away h)).comp
          (Spec.preimage (h₀ ≫ pullback.snd (χ'.c ≫ f₁) χ₁.c)).hom)) ≫ χ₁.c := by
      rw [hspec, hφ, ← hh₀]
      simp only [Category.assoc, pullback.condition]
    exact key
  · have hpt2 : ∀ x, (Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S₀ (Localization.Away h)).comp
        (Spec.preimage (h₀ ≫ pullback.snd (χ'.c ≫ f₁) χ₁.c)).hom))).base x =
        (pullback.snd (χ'.c ≫ f₁) χ₁.c).base
          (h₀.base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S₀ (Localization.Away h)))).base x)) := fun x => by
      rw [hφ]; rfl
    exact (hpt2 w₂).trans (by rw [hw₂, hwa, hq2])

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleRefinement
