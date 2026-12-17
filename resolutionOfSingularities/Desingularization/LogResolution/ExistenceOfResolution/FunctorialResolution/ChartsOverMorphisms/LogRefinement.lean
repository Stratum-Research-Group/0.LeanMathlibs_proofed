import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.RefinementConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.Composition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogRefinement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

section

variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' T : Type u) [CommRing S''] [CommRing T] [Algebra χ.S S'']
  [Algebra S'' T] [Algebra χ.S T] [IsScalarTower χ.S S'' T] [Algebra.Etale χ.S S''] [Algebra.Etale χ.S T]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleTowerLogLift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ T) where
  Φ := algebraMap S'' T
  a := fun i l => if i = l ∧ l ∈ χ.C.xs then 1 else 0
  a_zero := by
    intro i l hl
    have hl' : l ∉ χ.C.xs := hl
    simp [hl']
  u := fun _ => 1
  u_unit := fun _ => isUnit_one
  hx := by
    intro i hi
    have hi' : i ∈ χ.C.xs := hi
    rw [mul_one, Finset.prod_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [hi', and_self, if_true, pow_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_coord]
    exact (IsScalarTower.algebraMap_apply χ.S S'' T _).symm
  v := 1
  v_unit := isUnit_one
  map_relation := by rw [one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining, ← IsScalarTower.algebraMap_apply]
  wπ := 1
  wπ_unit := isUnit_one
  hπ := by
    rw [mul_one]
    change algebraMap S'' T (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').coord i ^ χ.C.α i) = ∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ T).coord i ^ χ.C.α i
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.algebraMap_monomial, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.algebraMap_monomial, ← IsScalarTower.algebraMap_apply]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.log_refinement_at_points (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftExistsAtPoints.{u} p) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomainSmooth.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.TiltColumnsPullback.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogRefinementAtPoints.{u} p := by
  intro s X₁ X' f₁ hf₁ χ₁ L₁ γ₁ h₁ χ' L' γ' h' φ hφ w' hz
  obtain ⟨S'', _, _, _, w'', Φ, hw'', hoi, hcomp⟩ := hL s X₁ X' f₁ hf₁ χ₁ L₁ γ₁ h₁ χ' L' γ' h' φ hφ w' hz
  have hc'' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S'')) ≫ χ'.c) ≫ f₁ =
      Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S'').comp φ)) ≫ χ₁.c := by
    rw [Category.assoc, hφ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have hz'' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S'')) ≫ χ'.c).base w'' ∈ (X'.π.support : Set X'.V) := by
    show χ'.c.base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S''))).base w'') ∈ _
    rw [hw'']; exact hz
  obtain ⟨h, w₂, hw₂, hoi₂, hd1, hd2, hsm⟩ :=
    hD s X₁ X' f₁ hf₁ χ₁ L₁ γ₁ h₁ χ' L' γ' h' S'' Φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S'').comp φ) hcomp hc'' w'' hz''
  have hspec : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h))) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S'' (Localization.Away h))) ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S'')) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_comp_localizationQuotientMap χ' S'' (Localization.Away h), CommRingCat.ofHom_comp, Spec.map_comp]
  have hpt : ∀ x, (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h)))).base x =
      (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S''))).base
        ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ' S'' (Localization.Away h)))).base x) := fun x => by
    rw [hspec]; rfl
  have hw₂' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h)))).base w₂ = w' :=
    (hpt w₂).trans (by rw [hw₂, hw''])
  obtain ⟨f, hf⟩ := h'.2.2.1
  have hstrict := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_isStrict X' χ' L' γ' h' (Localization.Away h) hd1 hd2
    ⟨(algebraMap χ'.S (Localization.Away h)).comp f, RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) hf⟩
  let Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₁.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.logChartHomComp Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleTowerLogLift χ' S'' (Localization.Away h))
  have hqT : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h)).comp φ).comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Ψ.Φ := by
    refine RingHom.ext fun x => ?_
    have e := DFunLike.congr_fun hcomp x
    have e2 := DFunLike.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_comp_localizationQuotientMap χ' S'' (Localization.Away h) (p := p)) (φ (Ideal.Quotient.mk _ x))
    simp only [RingHom.comp_apply] at e e2 ⊢
    rw [← e2, e]
    rfl
  have key : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h))) ≫ χ'.c) ≫ f₁ =
      Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h)).comp φ)) ≫ χ₁.c := by
    rw [Category.assoc, hφ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have hpt3 : ∀ x, (Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h)).comp φ))).base x =
      (Spec.map (CommRingCat.ofHom φ)).base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h)))).base x) :=
    fun x => by rw [CommRingCat.ofHom_comp, Spec.map_comp]; rfl
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ' (Localization.Away h), L', γ', w₂, hstrict, fun o => ?_, ?_,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_over X' χ' L' (Localization.Away h) w₂ w' hw₂'⟩
  · change IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h))) ≫ χ'.c)
    rw [hspec]
    infer_instance
  · exact ⟨Ψ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h)).comp φ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Ψ.Φ, hqT, Ideal.quotientMap_comp_mk _, key,
      (hpt3 w₂).trans (by rw [hw₂']), hsm,
      hC s X₁ X' f₁ hf₁ χ₁ L₁ γ₁ h₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ' (Localization.Away h)) L' γ' hstrict Ψ _ hqT key⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogRefinement
