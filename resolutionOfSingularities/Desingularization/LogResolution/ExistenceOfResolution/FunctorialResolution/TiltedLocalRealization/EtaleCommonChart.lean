import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoodLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.ChartDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.QuotientMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.NormComparisonOnEtaleChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.EtaleCommonChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.logLiftOfEq {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S')
    (e : S →+* S') (hxs : C'.xs = C.xs) (ht : ∀ i, C'.coord i = e (C.coord i)) (hα : C'.α = C.α) (hg : C'.g = e C.g) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C' where
  Φ := e
  a := fun i l => if i = l ∧ l ∈ C.xs then 1 else 0
  a_zero := by
    intro i l hl
    rw [hxs] at hl
    simp [hl]
  u := fun _ => 1
  u_unit := fun _ => isUnit_one
  hx := by
    intro i hi
    rw [mul_one, Finset.prod_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [hi, ht]
  v := 1
  v_unit := isUnit_one
  map_relation := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, one_mul, map_sub, map_natCast, map_mul, map_prod, map_pow, ht, hα, hg]
  wπ := 1
  wπ_unit := isUnit_one
  hπ := by
    simp only [mul_one, map_prod, map_pow, ht, hα]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_etale_common_chart {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData) (D : ℕ)
    (hA : ∀ z ∈ (X.π.support : Set X.V), ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ),
      χ.IsStrictWithColours X L γ ∧ IsOpenImmersion χ.c ∧ z ∈ Set.range χ.c.base ∧ ∃ (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D χ L tb Jb)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hχ : χ.IsStrictWithColours X L γ) (w : χ.Domain)
    (hz : χ.c.base w ∈ (X.π.support : Set X.V)) :
    ∃ (χ₄ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ₄.C)
      (ψq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ₄.S ⧸ Ideal.span {χ₄.C.equation p})),
      Ψ.Φ.Etale ∧ ψq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Ψ.Φ ∧
      χ₄.c = Spec.map (CommRingCat.ofHom ψq) ≫ χ.c ∧ IsOpenImmersion (Spec.map (CommRingCat.ofHom ψq)) ∧
      (∃ w₄ : χ₄.Domain, (Spec.map (CommRingCat.ofHom ψq)).base w₄ = w) ∧
      ∃ (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L₁ : Fin s → Finset (Fin χ₁.n)) (γ₁ : Fin χ₁.n → ℕ) (tb₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ₁.S)
        (Jb₁ : tb₁.Vb.X.IdealSheafData) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₁.C χ₄.C)
        (φq : (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) →+* (χ₄.S ⧸ Ideal.span {χ₄.C.equation p})),
        χ₁.IsStrictWithColours X L₁ γ₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D χ₁ L₁ tb₁ Jb₁ ∧
        φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧ χ₄.c = Spec.map (CommRingCat.ofHom φq) ≫ χ₁.c := by
  obtain ⟨χ₁, L₁, γ₁, h₁, hoi₁, ⟨w₁, hw₁⟩, tb₁, Jb₁, hT⟩ := hA _ hz
  have := χ₁.et
  have := χ.et
  obtain ⟨q, hq1, hq2⟩ := Scheme.Pullback.exists_preimage_pullback (f := χ.c) (g := χ₁.c) w w₁ hw₁.symm
  obtain ⟨S₀, _, _, _, hS₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.etale_neighborhood_lift χ.S (χ.C.equation p) _ (pullback.fst χ.c χ₁.c) inferInstance q
  obtain ⟨h₀, hh₀, ⟨wa, hwa⟩, hoi₀⟩ :=
    hS₀ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S₀).equation p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ S₀) (Ideal.quotientMap_comp_mk _)
  have hwa' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S₀))).base wa = w := by
    rw [← hh₀, Scheme.Hom.comp_apply, hwa, hq1]
  have hza : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S₀).c.base wa = χ.c.base w := by
    change (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S₀)) ≫ χ.c).base wa = _
    rw [Scheme.Hom.comp_apply, hwa']
  obtain ⟨h, w₂, hw₂, hoi₂, hd1, hd2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.localized_chart_domain s X χ L γ hχ S₀ wa (by rw [hza]; exact hz)
  have hspec : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h))) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S₀ (Localization.Away h))) ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S₀)) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_comp_localizationQuotientMap χ S₀ (Localization.Away h), CommRingCat.ofHom_comp, Spec.map_comp]
  have hoiT : IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h)))) := by
    have : IsOpenImmersion (pullback.fst χ.c χ₁.c) := inferInstance
    have := hoi₀ this
    rw [hspec]
    infer_instance
  have hpt : ∀ x, (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h)))).base x =
      (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S₀))).base
        ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S₀ (Localization.Away h)))).base x) := fun x => by
    rw [hspec]; rfl
  have hw₂' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h)))).base w₂ = w :=
    (hpt w₂).trans (by rw [hw₂, hwa'])
  set φ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S₀ (Localization.Away h)).comp (Spec.preimage (h₀ ≫ pullback.snd χ.c χ₁.c)).hom with hφdef
  have hφ : Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S₀ (Localization.Away h))) ≫ (h₀ ≫ pullback.snd χ.c χ₁.c) := by
    rw [hφdef, CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, Spec.map_preimage]
  have key : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)).c = Spec.map (CommRingCat.ofHom φ) ≫ χ₁.c := by
    change Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h))) ≫ χ.c = _
    rw [hspec, hφ, ← hh₀]
    simp only [Category.assoc, pullback.condition]
  obtain ⟨f, hf⟩ := hχ.2.2.1
  have hstr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_isStrict X χ L γ hχ (Localization.Away h) hd1 hd2
    ⟨(algebraMap χ.S (Localization.Away h)).comp f,
      RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) hf⟩
  have hz₂ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)).c.base w₂ ∈ (X.π.support : Set X.V) := by
    have hpt : ∀ x, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)).c.base x =
        χ.c.base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h)))).base x) := fun x => rfl
    rw [hpt, hw₂']; exact hz
  obtain ⟨S₃, iR, iA, iE, w₃, Φ, hw₃, hoi₃, hΦ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_log_chart_hom_of_quotient_map (p := p) s X X (𝟙 X.V)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id X) χ₁ L₁ γ₁ h₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)) L γ hstr φ
    (by rw [Category.comp_id]; exact key) w₂ hz₂
  letI iA' : Algebra (Localization.Away h) S₃ := iA
  haveI iE' : Algebra.Etale (Localization.Away h) S₃ := iE
  have hcomp : Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)) S₃).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h)))) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)) S₃)) ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h))) := by
    rw [← Spec.map_comp]; rfl
  have hcomp2 : Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)) S₃).comp φ)) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)) S₃)) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp]; rfl
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)) S₃, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.logLiftOfEq χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)) S₃) ((algebraMap (Localization.Away h) S₃).comp
      (algebraMap χ.S (Localization.Away h))) rfl (fun _ => rfl) rfl rfl,
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)) S₃).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h)), ?_, ?_, ?_, ?_, ⟨w₃, ?_⟩,
    χ₁, L₁, γ₁, tb₁, Jb₁, Φ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)) S₃).comp φ, h₁, hT, hΦ, ?_⟩
  · have e1 : (algebraMap χ.S (Localization.Away h)).Etale := RingHom.etale_algebraMap.2 inferInstance
    have e2 : (algebraMap (Localization.Away h) S₃).Etale := RingHom.etale_algebraMap.2 iE'
    exact RingHom.Etale.stableUnderComposition _ _ e1 e2
  · ext x
    rfl
  · erw [hcomp, Category.assoc]; rfl
  · erw [hcomp]; exact @IsOpenImmersion.comp _ _ _ _ _ hoi₃ hoiT
  · erw [hcomp, Scheme.Hom.comp_apply, hw₃, hw₂']
  · erw [hcomp2, Category.assoc, ← key]; rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.EtaleCommonChart
