import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.Exponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.QuotientMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.TransportConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SameCenterRefinement.Refinements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.AwayDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.BaseChangeCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.GeneratingLogLifts
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.exists_generating_logLift {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (hπ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ₀ X.π)
    {n₂ : ℕ} {S₂ : Type u} [CommRing S₂] (C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₂ S₂)
    (φ : (S₂ ⧸ Ideal.span {C₂.equation p}) →+* (χ₀.S ⧸ Ideal.span {χ₀.C.equation p}))
    (hspan0 : Ideal.span {φ (Ideal.Quotient.mk _ (∏ i, C₂.coord i ^ C₂.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ l, χ₀.C.coord l ^ χ₀.C.α l)})
    (w₀ : χ₀.Domain) (hw₀ : χ₀.c.base w₀ ∈ (X.π.support : Set X.V)) :
    ∃ (χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ'' X.π ∧
    ∃ (φ₀ : (χ₀.S ⧸ Ideal.span {χ₀.C.equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p})) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₂ χ''.C),
      χ''.c = Spec.map (CommRingCat.ofHom φ₀) ≫ χ₀.c ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom φ₀)) ∧ w₀ ∈ Set.range (Spec.map (CommRingCat.ofHom φ₀)).base ∧
      (φ₀.comp φ).comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ := by
  have hw2 : w₀ ∈ (X.π.comap χ₀.c).support := by
    rw [Scheme.IdealSheafData.support_comap]; exact hw₀
  obtain ⟨J, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (X.π.comap χ₀.c)
  have hJ' : J = Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ l, χ₀.C.coord l ^ χ₀.C.α l)} := by
    have := hπ₀
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary, hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf] at this
    exact SetLike.coe_injective this
  rw [hJ, hJ'] at hw2
  have hq0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.mem_of_mem_support_span_singleton _ w₀ hw2
  obtain ⟨h₂, hh₂, hdom⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.exists_away_domain_of_mem X χ₀ w₀
  let χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h₂
  haveI : IsDomain (χ'.S ⧸ Ideal.span {χ'.C.equation p}) := hdom
  let eQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h₂) (p := p)
  have heQm : ∀ x, eQ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap χ₀.S (Localization.Away h₂) x) :=
    fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk χ₀ _ x
  have hmon' : eQ (Ideal.Quotient.mk _ (∏ l, χ₀.C.coord l ^ χ₀.C.α l)) =
      Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ l, χ'.C.coord l ^ χ'.C.α l) := by
    rw [heQm, map_prod]; simp only [map_pow]; rfl
  have hspan' : Ideal.span {(eQ.comp φ) (Ideal.Quotient.mk _ (∏ i, C₂.coord i ^ C₂.α i))} =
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
  obtain ⟨h, T, u, a, hhq, huU, hTx, hT, hsupp, -, hexp, hunit⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_log_chart_hom_exponents χ' C₂ (eQ.comp φ) hspan' q
  obtain ⟨S'', i1, i2, i3, i4, q'', hq'', Φ, hc, hOI, hcomm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.log_lift_of_monomial_presentation χ' C₂ (eQ.comp φ) q hq h T u a hhq huU
    hTx hT hsupp hexp hunit
  let φ₀ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'').comp eQ
  have hφ₀def : CommRingCat.ofHom φ₀ = CommRingCat.ofHom eQ ≫ CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'') := rfl
  have hoe : IsOpenImmersion (Spec.map (CommRingCat.ofHom eQ)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isOpenImmersion_localizationMap χ₀ h₂
  have hOI0 : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ₀)) := by
    rw [hφ₀def, Spec.map_comp]
    exact @IsOpenImmersion.comp _ _ _ _ _ hOI hoe
  let χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p :=
    { n := χ'.n, S := S'', instCommRingChartRing := i1, C := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' S'',
      c := Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'')) ≫ χ'.c,
      et := by have := χ'.et; infer_instance }
  let Ψ : χ₀.S →+* S'' := (algebraMap χ'.S S'').comp (algebraMap χ₀.S (Localization.Away h₂))
  have h5 : φ₀.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk (Ideal.span {χ''.C.equation p})).comp Ψ := by
    ext x
    rfl
  have h6 : χ''.c = Spec.map (CommRingCat.ofHom φ₀) ≫ χ₀.c := by
    change Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'')) ≫ Spec.map (CommRingCat.ofHom eQ) ≫ χ₀.c = _
    rw [hφ₀def, Spec.map_comp, Category.assoc]
    rfl
  have hmon'' : φ₀ (Ideal.Quotient.mk _ (∏ l, χ₀.C.coord l ^ χ₀.C.α l)) =
      Ideal.Quotient.mk (Ideal.span {χ''.C.equation p}) (∏ l, χ''.C.coord l ^ χ''.C.α l) := by
    have := congrArg (fun f => f (∏ l, χ₀.C.coord l ^ χ₀.C.α l)) h5
    simp only [RingHom.comp_apply] at this
    rw [this, map_prod]; simp only [map_pow]; rfl
  have hPi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary χ'' X.π := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.HasMonomialBoundary
    rw [h6, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq φ₀ (X.π.comap χ₀.c) _ hπ₀, hmon'']
  refine ⟨χ'', hPi, φ₀, Φ, h6, hOI0, ?_, hcomm⟩
  refine ⟨⟨q'', hq''⟩, ?_⟩
  change PrimeSpectrum.comap φ₀ ⟨q'', hq''⟩ = w₀
  apply PrimeSpectrum.ext
  change Ideal.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'').comp eQ) q'' = _
  rw [← hqc, ← hc]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.GeneratingLogLifts
