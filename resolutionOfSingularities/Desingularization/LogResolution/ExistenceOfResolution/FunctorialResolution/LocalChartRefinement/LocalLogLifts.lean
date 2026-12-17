import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.QuotientRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.Exponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.QuotientMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.AwayDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.BaseChangeCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.LogLiftRefinement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalChartRefinement.LocalLogLifts
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalChartRefinement.exists_domain_localization {V : Scheme.{u}} {s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))} {π : V.IdealSheafData} {ι : Type}
    {B : ι → Set V} (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (w : χ.Domain) :
    ∃ h : χ.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ h ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal ∧
      IsDomain (Localization.Away h ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).equation p}) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.isNoetherianRing_chart χ
  let F : χ.S := χ.C.equation p
  let w' : PrimeSpectrum (χ.S ⧸ Ideal.span {F}) := w
  have hregE : IsRegularLocalRing (Localization.AtPrime w'.asIdeal) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.isRegularLocalRing_atPrime_of_stalk
    have := χ.et
    have : IsLocallyNoetherian χ.Domain :=
      (inferInstance : IsLocallyNoetherian (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {F}))))
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isRegularLocalRing_stalk_of_etale χ.c w (hV.2.2.2.2.1 _)
  obtain ⟨h, hQ, H⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.exists_isDomain_away_quotient F w'.asIdeal inferInstance
  refine ⟨h, hQ, ?_⟩
  have hd := H h dvd_rfl hQ
  have hFF : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).equation p = algebraMap χ.S (Localization.Away h) F := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ _
  rw [hFF]
  exact hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalChartRefinement.exists_local_logLift {V : Scheme.{u}} {s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))} {π : V.IdealSheafData} {ι : Type}
    {B : ι → Set V} (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B) (χ₂ χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (hπ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ₂.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₂.C.equation p}) (∏ i, χ₂.C.coord i ^ χ₂.C.α i)} : Set _))
    (hπ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ₀.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ χ₀.C.α i)} : Set _))
    (φ : (χ₂.S ⧸ Ideal.span {χ₂.C.equation p}) →+* (χ₀.S ⧸ Ideal.span {χ₀.C.equation p}))
    (hφ : χ₀.c = Spec.map (CommRingCat.ofHom φ) ≫ χ₂.c)
    (w₀ : Spec (CommRingCat.of (χ₀.S ⧸ Ideal.span {χ₀.C.equation p}))) (hw₀ : χ₀.c.base w₀ ∈ (π.support : Set V)) :
    ∃ (h₂ : χ₀.S) (S'' : Type u) (_ : CommRing S'') (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h₂).S S'')
      (_ : Algebra.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h₂).S S'') (_ : Algebra.EssFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h₂).S S'')
      (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₂.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h₂) S'')),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h₂) S'').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h₂) (p := p))))) ∧
      w₀ ∈ Set.range (Spec.map (CommRingCat.ofHom
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h₂) S'').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h₂) (p := p))))).base ∧
      (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h₂) S'').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h₂) (p := p))).comp φ).comp
        (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ := by
  have hw2 : w₀ ∈ (π.comap χ₀.c).support := by
    rw [Scheme.IdealSheafData.support_comap]; exact hw₀
  obtain ⟨J, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (π.comap χ₀.c)
  have hJ' : J = Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ l, χ₀.C.coord l ^ χ₀.C.α l)} := by
    have := hπ₀
    rw [hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf] at this
    exact SetLike.coe_injective this
  rw [hJ, hJ'] at hw2
  have hq0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.mem_of_mem_support_span_singleton _ w₀ hw2
  have hspan0 : Ideal.span {φ (Ideal.Quotient.mk _ (∏ i, χ₂.C.coord i ^ χ₂.C.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ l, χ₀.C.coord l ^ χ₀.C.α l)} := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq φ (π.comap χ₂.c) _ hπ₂
    rw [← Scheme.IdealSheafData.comap_comp, ← hφ] at h1
    rw [hπ₀] at h1
    exact SetLike.coe_injective h1.symm
  obtain ⟨h₂, hh₂, hdom⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalChartRefinement.exists_domain_localization hV χ₀ w₀
  let χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h₂
  haveI : IsDomain (χ'.S ⧸ Ideal.span {χ'.C.equation p}) := hdom
  let eQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h₂) (p := p)
  have heQm : ∀ x, eQ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap χ₀.S (Localization.Away h₂) x) :=
    fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk χ₀ _ x
  have hmon' : eQ (Ideal.Quotient.mk _ (∏ l, χ₀.C.coord l ^ χ₀.C.α l)) =
      Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ l, χ'.C.coord l ^ χ'.C.α l) := by
    rw [heQm, map_prod]; simp only [map_pow]; rfl
  have hspan' : Ideal.span {(eQ.comp φ) (Ideal.Quotient.mk _ (∏ i, χ₂.C.coord i ^ χ₂.C.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ l, χ'.C.coord l ^ χ'.C.α l)} := by
    have := congrArg (Ideal.map eQ) hspan0
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, hmon'] at this
    exact this
  obtain ⟨w₁, hw₁⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.mem_range_localizationMap_iff χ₀ h₂ w₀).1 hh₂
  have hw₁' : PrimeSpectrum.comap eQ w₁ = w₀ := hw₁
  let q : Ideal (χ'.S ⧸ Ideal.span {χ'.C.equation p}) := (w₁ : PrimeSpectrum _).asIdeal
  have hqc : q.comap eQ = (w₀ : PrimeSpectrum _).asIdeal := congrArg PrimeSpectrum.asIdeal hw₁'
  haveI : q.IsPrime := (w₁ : PrimeSpectrum _).isPrime
  have hq : Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ l, χ'.C.coord l ^ χ'.C.α l) ∈ q := by
    have h3 : Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ l, χ₀.C.coord l ^ χ₀.C.α l) ∈ q.comap eQ := by
      rw [hqc]; exact hq0
    have h4 := Ideal.mem_comap.1 h3
    convert h4 using 1
    exact hmon'.symm
  obtain ⟨h, T, u, a, hhq, huU, hTx, hT, hsupp, -, hexp, hunit⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_log_chart_hom_exponents χ' χ₂.C (eQ.comp φ) hspan' q
  obtain ⟨S'', i1, i2, i3, i4, q'', hq'', Φ, hc, hOI, hcomm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.log_lift_of_monomial_presentation χ' χ₂.C (eQ.comp φ) q hq h T u a hhq huU
    hTx hT hsupp hexp hunit
  let φ₀ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'').comp eQ
  have hφ₀def : CommRingCat.ofHom φ₀ = CommRingCat.ofHom eQ ≫ CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'') := rfl
  have hoe : IsOpenImmersion (Spec.map (CommRingCat.ofHom eQ)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isOpenImmersion_localizationMap χ₀ h₂
  have hOI0 : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ₀)) := by
    rw [hφ₀def, Spec.map_comp]
    exact @IsOpenImmersion.comp _ _ _ _ _ hOI hoe
  refine ⟨h₂, S'', i1, i2, i3, i4, Φ, hOI0, ?_, hcomm⟩
  refine ⟨⟨q'', hq''⟩, ?_⟩
  change PrimeSpectrum.comap φ₀ ⟨q'', hq''⟩ = w₀
  apply PrimeSpectrum.ext
  change Ideal.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'').comp eQ) q'' = _
  rw [← hqc, ← hc]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalChartRefinement.LocalLogLifts
