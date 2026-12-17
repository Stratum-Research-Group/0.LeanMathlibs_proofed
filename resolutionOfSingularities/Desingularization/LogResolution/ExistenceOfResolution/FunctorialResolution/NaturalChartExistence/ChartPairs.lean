import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogRefinement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.ChartDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.Composition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.Exponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.QuotientMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.Units
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.ChartPairs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.exists_ringHom_factor {V B : Scheme.{u}} {R R' : Type u} [CommRing R] [CommRing R'] (c : Spec (CommRingCat.of R) ⟶ V)
    (ρ : V ⟶ B) (cB : Spec (CommRingCat.of R') ⟶ B) [IsOpenImmersion cB]
    (h : Set.range (c ≫ ρ).base ⊆ Set.range cB.base) :
    ∃ φ : R' →+* R, c ≫ ρ = Spec.map (CommRingCat.ofHom φ) ≫ cB := by
  refine ⟨(Spec.preimage (IsOpenImmersion.lift cB (c ≫ ρ) h)).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.exists_chartPair (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    (hπ : X.π = Bs.X.π.comap ρ) (z : X.V) (hz : z ∈ (X.π.support : Set X.V)) :
    ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
      (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Bs.X.V p) (LB : Fin sB → Finset (Fin χB.n)) (γB : Fin χB.n → ℕ) (Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χB.C χ.C),
      χ.IsStrictWithColours X L γ ∧ IsOpenImmersion χ.c ∧ χB.IsStrictWithColours Bs.X LB γB ∧ IsOpenImmersion χB.c ∧
      (∃ f : (χB.S ⧸ Ideal.span {χB.C.equation p}) →+* (χ.S ⧸ Ideal.span {χ.C.equation p}),
        f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Ψ.Φ ∧
        Spec.map (CommRingCat.ofHom f) ≫ χB.c = χ.c ≫ ρ) ∧ z ∈ Set.range χ.c.base := by
  have hzB : ρ.base z ∈ (Bs.X.π.support : Set Bs.X.V) := by
    have h1 : z ∈ ((Bs.X.π.comap ρ).support : Set X.V) := hπ ▸ hz
    rwa [Scheme.IdealSheafData.support_comap] at h1
  obtain ⟨χB, LB, γB, hB, hoiB, hzB', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hS sB Bs.X ⊤ (ρ.base z) trivial hzB
  obtain ⟨χ0, L0, γ0, h0, hoi0, hz0, hU0⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hS s X (ρ ⁻¹ᵁ χB.c.opensRange) z (by simpa using hzB') hz
  have hrange : Set.range (χ0.c ≫ ρ).base ⊆ Set.range χB.c.base := by
    rintro _ ⟨w, rfl⟩
    have h1 := hU0 ⟨w, rfl⟩
    simpa using h1
  obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.exists_ringHom_factor χ0.c ρ χB.c hrange
  obtain ⟨w0, hw0⟩ := hz0
  have hBc := hB
  have h0c := h0
  obtain ⟨-, -, ⟨fS, hfS⟩, -, hπ1, -⟩ := hB
  obtain ⟨-, hd', ⟨fS', hfS'⟩, -, hπ', -⟩ := h0
  have hcomap : X.π.comap χ0.c = (Bs.X.π.comap χB.c).comap (Spec.map (CommRingCat.ofHom φ)) := by
    rw [hπ, ← Scheme.IdealSheafData.comap_comp, hφ, Scheme.IdealSheafData.comap_comp]
  have hspan : Ideal.span {φ (Ideal.Quotient.mk _ (∏ i, χB.C.coord i ^ χB.C.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ0.C.equation p}) (∏ l, χ0.C.coord l ^ χ0.C.α l)} := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq φ (Bs.X.π.comap χB.c) _ hπ1
    rw [← hcomap, hπ'] at h1
    exact SetLike.coe_injective h1.symm
  have hw2 : w0 ∈ (X.π.comap χ0.c).support := by
    rw [Scheme.IdealSheafData.support_comap]
    show χ0.c.base w0 ∈ (X.π.support : Set X.V)
    rw [hw0]
    exact hz
  obtain ⟨J, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (X.π.comap χ0.c)
  have hJ' : J = Ideal.span {Ideal.Quotient.mk (Ideal.span {χ0.C.equation p}) (∏ l, χ0.C.coord l ^ χ0.C.α l)} := by
    have := hπ'
    rw [hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf] at this
    exact SetLike.coe_injective this
  rw [hJ, hJ'] at hw2
  have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.mem_of_mem_support_span_singleton _ w0 hw2
  obtain ⟨h, T, u, a, hhq, huU, hTx, hT, hsupp, -, hexp, hunit⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_log_chart_hom_exponents χ0 χB.C φ hspan
    (show PrimeSpectrum _ from w0).asIdeal
  obtain ⟨S'', i1, i2, i3, q'', hq'', Φ, hc, hOI, hcomm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_log_chart_hom_units χ0 χB.C fS hfS fS' hfS' φ
    (show PrimeSpectrum _ from w0).asIdeal hq h T u a hhq huU hTx hT hsupp hexp hunit
  let w'' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ0 S'').Domain := (⟨q'', hq''⟩ : PrimeSpectrum _)
  have hw'' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 S''))).base w'' = w0 := by
    change PrimeSpectrum.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 S'') ⟨q'', hq''⟩ = w0
    exact PrimeSpectrum.ext hc
  have hz'' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ0 S'').c.base w'' ∈ (X.π.support : Set X.V) := by
    show χ0.c.base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 S''))).base w'') ∈ (X.π.support : Set X.V)
    rw [hw'', hw0]
    exact hz
  obtain ⟨hh, w₂, hw₂, hoi₂, hd1, hd2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.localized_chart_domain s X χ0 L0 γ0 h0c S'' w'' hz''
  have hspec : Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 (Localization.Away hh))) =
      Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ0 S'' (Localization.Away hh))) ≫
        Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 S'')) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_comp_localizationQuotientMap χ0 S'' (Localization.Away hh), CommRingCat.ofHom_comp, Spec.map_comp]
  have hpt : ∀ x, (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 (Localization.Away hh)))).base x =
      (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 S''))).base
        ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ0 S'' (Localization.Away hh)))).base x) := fun x => by
    rw [hspec]; rfl
  have hw₂' : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 (Localization.Away hh)))).base w₂ = w0 :=
    (hpt w₂).trans (by rw [hw₂, hw''])
  have hstrict := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart_isStrict X χ0 L0 γ0 h0c (Localization.Away hh) hd1 hd2
    ⟨(algebraMap χ0.S (Localization.Away hh)).comp fS',
      RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) hfS'⟩
  let Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χB.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ0 (Localization.Away hh)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.logChartHomComp Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleTowerLogLift χ0 S'' (Localization.Away hh))
  have hqT : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 (Localization.Away hh)).comp φ).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk _).comp Ψ.Φ := by
    refine RingHom.ext fun x => ?_
    have e := DFunLike.congr_fun hcomm x
    have e2 := DFunLike.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_comp_localizationQuotientMap χ0 S'' (Localization.Away hh) (p := p))
      (φ (Ideal.Quotient.mk _ x))
    simp only [RingHom.comp_apply] at e e2 ⊢
    rw [← e2, e]
    rfl
  have key : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 (Localization.Away hh))) ≫ χ0.c) ≫ ρ =
      Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 (Localization.Away hh)).comp φ)) ≫ χB.c := by
    rw [Category.assoc, hφ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ0 (Localization.Away hh), L0, γ0, χB, LB, γB, Ψ, hstrict, ?_, hBc, hoiB,
    ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 (Localization.Away hh)).comp φ, hqT, key.symm⟩, ⟨w₂, ?_⟩⟩
  · change IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 (Localization.Away hh))) ≫ χ0.c)
    rw [hspec]
    infer_instance
  · change χ0.c.base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ0 (Localization.Away hh)))).base w₂) = z
    rw [hw₂', hw0]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.ChartPairs
