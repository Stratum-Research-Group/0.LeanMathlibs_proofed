import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ValuationSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
universe u

open AlgebraicGeometry CategoryTheory Opposite

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_appLE_eq {R T : CommRingCat.{u}} (φ : R ⟶ T) {X : Scheme.{u}} (c : Spec R ⟶ X) [IsOpenImmersion c]
    (h : ⊤ ≤ (Spec.map φ ≫ c) ⁻¹ᵁ (c ''ᵁ ⊤)) :
    (Scheme.ΓSpecIso R).inv ≫ (c.appIso ⊤).inv ≫ (Spec.map φ ≫ c).appLE (c ''ᵁ ⊤) ⊤ h ≫ (Scheme.ΓSpecIso T).hom = φ := by
  simp only [Scheme.Hom.comp_appLE, Category.assoc, Scheme.Hom.appIso_inv_app_assoc]
  have key : ∀ (U : (Spec R).Opens) (hU : U = ⊤) (i : op ⊤ ⟶ op U) (h' : ⊤ ≤ Spec.map φ ⁻¹ᵁ U),
      (Spec R).presheaf.map i ≫ (Spec.map φ).appLE U ⊤ h' = (Spec.map φ).appTop := by
    intro U hU i h'
    subst hU
    rw [Scheme.Hom.map_appLE]
    exact Scheme.Hom.appLE_eq_app _
  erw [reassoc_of% (key (c ⁻¹ᵁ c ''ᵁ ⊤) (by simp) _ h)]
  rw [Scheme.ΓSpecIso_naturality]
  simp

end

open AlgebraicGeometry CategoryTheory Opposite NNReal

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {k K : Type u} [CommRing k] [Field K]
    [Algebra k K] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc k K) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) [IsOpenImmersion χ.c]
    (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) (s : χ.S) : K :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M (χ.c ''ᵁ ⊤) hgen ((χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ s)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.preimage_image_top_eq_top {R T : CommRingCat.{u}} (φ : R ⟶ T) {X : Scheme.{u}} (c : Spec R ⟶ X) [IsOpenImmersion c] :
    (Spec.map φ ≫ c) ⁻¹ᵁ (c ''ᵁ ⊤) = ⊤ := by
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.sectionValue_chart (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} {R : CommRingCat.{u}}
    (φ : R ⟶ CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) {X : Scheme.{u}} (c : Spec R ⟶ X) [IsOpenImmersion c]
    (hU : (Spec.map φ ≫ c) ⁻¹ᵁ (c ''ᵁ ⊤) = ⊤) (r : R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp (Spec.map φ ≫ c) (c ''ᵁ ⊤) hU ((c.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv r)) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) (φ r) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue
  congr 1
  have := congrArg (fun f => f.hom r) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_appLE_eq φ c hU.ge)
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.sectionValue_chart' (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} {R : CommRingCat.{u}}
    (φ : R ⟶ CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) {X : Scheme.{u}} (c : Spec R ⟶ X) [IsOpenImmersion c]
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X) (hg : g = Spec.map φ ≫ c)
    (hU : g ⁻¹ᵁ (c ''ᵁ ⊤) = ⊤) (r : R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g (c ''ᵁ ⊤) hU ((c.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv r)) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) (φ r) := by
  subst hg; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.sectionValue_chart Vp φ c hU r

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom {X : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (j : χ.S →+* WittVector p O) {ξ : WittVector p O}
    (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) :
    (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {ξ}) :=
  (Ideal.quotEquivOfEq h).toRingHom.comp (Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl))))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom_mk {X : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (j : χ.S →+* WittVector p O) {ξ : WittVector p O}
    (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) (s : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j h (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j s) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotEquiv_comp_untiltPoint_eq {X : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (j : χ.S →+* WittVector p O) {ξ : WittVector p O}
    (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) :
    Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j h)) ≫ χ.c := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom
  rw [← Category.assoc, ← Spec.map_comp]; rfl

variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chartSectionFraction_eq (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤))
    (j : χ.S →+* WittVector p O) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart M P χ j) (s : χ.S) :
    ∃ h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s ∈ P.R,
      P.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j s)) := by
  obtain ⟨hξ, hi, -⟩ := hR
  have hg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotEquiv_comp_untiltPoint_eq χ j hξ
  have hU : (Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq hξ).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) ⁻¹ᵁ (χ.c ''ᵁ ⊤) = ⊤ := by
    rw [hg]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.preimage_image_top_eq_top _ _
  obtain ⟨h1, h2⟩ := hi (χ.c ''ᵁ ⊤) hsub hU hgen ((χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ s)))
  refine ⟨h1, ?_⟩
  have h3 := h2.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.sectionValue_chart' Vp _ χ.c _ hg hU _)
  exact h3

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IsRealizedOnChart (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    [IsOpenImmersion χ.c] (j : χ.S →+* WittVector p O) : Prop :=
  ∃ _ : Ideal.span {j (χ.C.equation p)} = Ideal.span {P.ξ},
    ∀ (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) (s : χ.S), ∃ h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s ∈ P.R,
      P.η ⟨_, h⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j s))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isRealizedOnChart_of_realizedChart (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (j : χ.S →+* WittVector p O) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart M P χ j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IsRealizedOnChart M P χ j :=
  ⟨hR.1, fun hgen s => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chartSectionFraction_eq M P χ hsub hgen j hR s⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.norm_mk_eq_untiltNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (a : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (Ideal.Quotient.mk _ a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ a := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.2.1
  rw [← Ideal.Quotient.eq]
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_chartSectionFraction (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤))
    (j : χ.S →+* WittVector p O) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IsRealizedOnChart M P χ j) (s : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s ∈ P.R ∧ P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ) := by
  obtain ⟨h, he⟩ := hR.2 hgen s
  refine ⟨h, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.valuation_eq_norm_of_mem P h, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap Vp P.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.norm_mk_eq_untiltNorm Vp P.ξ P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span Vp hR.1.symm]

end
end

open AlgebraicGeometry CategoryTheory Opposite NNReal

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.closedPoint_mem_basicOpen_iff {T : Type u} [CommRing T] [IsLocalRing T] {X : Scheme.{u}}
    (g : Spec (CommRingCat.of T) ⟶ X) (V : X.Opens) (hV : g ⁻¹ᵁ V = ⊤) (f : Γ(X, V)) :
    g.base (IsLocalRing.closedPoint T) ∈ X.basicOpen f ↔
      IsUnit ((Scheme.ΓSpecIso (CommRingCat.of T)).hom
        ((Spec (CommRingCat.of T)).presheaf.map (homOfLE hV.ge).op (g.app V f))) := by
  change IsLocalRing.closedPoint T ∈ g ⁻¹ᵁ X.basicOpen f ↔ _
  rw [Scheme.preimage_basicOpen]
  have h1 := Scheme.basicOpen_res (Spec (CommRingCat.of T)) (g.app V f) (homOfLE hV.ge).op
  rw [top_inf_eq] at h1
  rw [← h1, basicOpen_eq_of_affine']
  generalize (Scheme.ΓSpecIso (CommRingCat.of T)).hom _ = r
  show r ∉ (IsLocalRing.closedPoint T).asIdeal ↔ IsUnit r
  rw [IsLocalRing.closedPoint, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

end

open AlgebraicGeometry CategoryTheory Opposite NNReal

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_section_value_eq {ξ : WittVector p O} {R : CommRingCat.{u}}
    (φ : R ⟶ CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) {X : Scheme.{u}} (c : Spec R ⟶ X) [IsOpenImmersion c]
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X) (hg : g = Spec.map φ ≫ c)
    (hU : g ⁻¹ᵁ (c ''ᵁ ⊤) = ⊤) (r : R) :
    (Scheme.ΓSpecIso _).hom ((Spec _).presheaf.map (homOfLE hU.ge).op
      (g.app (c ''ᵁ ⊤) ((c.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv r)))) = φ r := by
  subst hg
  exact congrArg (fun f => f.hom r) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_appLE_eq φ c hU.ge)

variable {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isAffineOpen_preimage_chart (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc) :
    IsAffineOpen (Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) :=
  ((isAffineOpen_top _).image_of_isOpenImmersion χ.c).preimage_of_isOpenImmersion Uc.ι
    (by rw [Scheme.Opens.opensRange_ι]; exact hsub)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.exists_chart_section_eq (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc)
    (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) (a : Γ(Uc, Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤))) :
    ∃ s : χ.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToField M _ hgen a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s := by
  have hiso : IsIso (Uc.ι.app (χ.c ''ᵁ ⊤)) :=
    Scheme.Hom.isIso_app _ _ (by rw [Scheme.Opens.opensRange_ι]; exact hsub)
  obtain ⟨f, rfl⟩ : ∃ f, (Uc.ι.app (χ.c ''ᵁ ⊤)).hom f = a :=
    ⟨(inv (Uc.ι.app (χ.c ''ᵁ ⊤))).hom a, by
      rw [← CommRingCat.comp_apply, IsIso.inv_hom_id]; rfl⟩
  obtain ⟨r, rfl⟩ : ∃ r, (χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv r) = f :=
    ⟨(Scheme.ΓSpecIso _).hom ((χ.c.appIso ⊤).hom f), by simp⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨s, rfl⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (j : χ.S →+* WittVector p O) {ξ : WittVector p O}
    (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) [IsLocalRing (WittVector p O ⧸ Ideal.span {ξ})] : X :=
  (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j h)) ≫ χ.c).base (IsLocalRing.closedPoint _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) [IsOpenImmersion χ.c] (j : χ.S →+* WittVector p O) {ξ : WittVector p O}
    (h : Ideal.span {j (χ.C.equation p)} = Ideal.span {ξ}) [IsLocalRing (WittVector p O ⧸ Ideal.span {ξ})] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j h ∈ χ.c ''ᵁ ⊤ :=
  ⟨_, trivial, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.isUnit_chartSectionFraction_iff (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p)
    [IsOpenImmersion χ.c] (hsub : χ.c ''ᵁ ⊤ ≤ Uc) (j : χ.S →+* WittVector p O) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.IsRealizedOnChart M P χ j)
    [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤)) (s : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hR.1, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1)⟩) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s) ↔
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) = 1 := by
  set f := (χ.c.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s))
  set xu : (Uc : Scheme.{u}) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hR.1, hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1)⟩
  have hxu : xu ∈ Uc.ι ⁻¹ᵁ (χ.c ''ᵁ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre_mem_image χ j hR.1
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartSectionFraction M χ hgen s = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.sectionsToField M _ hgen ((Uc.ι.app (χ.c ''ᵁ ⊤)).hom f) := rfl
  rw [e1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkToField_germ M _ xu hxu, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.isUnitIn_point_stalkToField_iff M, ← Scheme.mem_basicOpen _ _ _ hxu,
    ← Scheme.preimage_basicOpen]
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre χ j hR.1 ∈ X.basicOpen f ↔ _
  have hU : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j hR.1)) ≫ χ.c) ⁻¹ᵁ (χ.c ''ᵁ ⊤) = ⊤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.preimage_image_top_eq_top _ _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chartCentre
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.closedPoint_mem_basicOpen_iff _ _ hU f, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.chart_section_value_eq _ χ.c _ rfl hU]
  change IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom χ j hR.1 (Ideal.Quotient.mk _ s)) ↔ _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.quotientChartHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp P.ξ P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_span Vp hR.1]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointCentres.ChartCentres
