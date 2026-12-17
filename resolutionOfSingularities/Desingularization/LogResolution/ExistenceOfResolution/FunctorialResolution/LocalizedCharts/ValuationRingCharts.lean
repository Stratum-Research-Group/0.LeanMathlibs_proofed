import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

section

variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (h : χ.S)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.etale_away : Algebra.Etale χ.S (Localization.Away h) := Algebra.Etale.of_isLocalizationAway h

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ (Localization.Away h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isLocalization_away_quotient :
    let := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h) (p := p)).toAlgebra
    IsLocalization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ h) (Localization.Away h ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).equation p}) := by
  let := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h) (p := p)).toAlgebra
  simp only [IsLocalization.Away, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk, ← Submonoid.map_powers]
  refine IsLocalization.of_surjective (S := Localization.Away h) (Submonoid.powers h) _ Ideal.Quotient.mk_surjective _
    Ideal.Quotient.mk_surjective ?_ ?_
  · ext x
    simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk χ _ x).symm
  · rw [Ideal.mk_ker, Ideal.mk_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_span]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isOpenImmersion_localizationMap :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h) (p := p)))) := by
  let := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h) (p := p)).toAlgebra
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isLocalization_away_quotient χ h
  exact IsOpenImmersion.of_isLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.mem_range_localizationMap_iff (w : χ.Domain) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ h ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal ↔
      w ∈ Set.range (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h) (p := p)))).base := by
  let := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h) (p := p)).toAlgebra
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isLocalization_away_quotient χ h
  have e := PrimeSpectrum.localization_away_comap_range
    (Localization.Away h ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away h)).equation p}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ h)
  change _ ↔ w ∈ Set.range (PrimeSpectrum.comap (algebraMap _ _))
  rw [e]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isLocalization_away :
    @IsLocalization.Away _ _ h (Localization.Away h) _ (algebraMap χ.S (Localization.Away h)).toAlgebra := by
  have e : (algebraMap χ.S (Localization.Away h)).toAlgebra = (inferInstance : Algebra χ.S (Localization.Away h)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [e]
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.globalIdealOfSpec_comap_localization (I : V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h) (p := p))) ≫ χ.c)) =
      (Ideal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h) (p := p)) (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c))) : Set _) := by
  rw [Scheme.IdealSheafData.comap_comp]
  obtain ⟨J, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (I.comap χ.c)
  rw [hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.globalIdealOfSpec_idealSheafOfIdeal, Ideal.span_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.preimage_coordinateZeroLocus (i : Fin χ.n) :
    (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h) (p := p)))).base ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ i =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ h) i := by
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map _ _).trans ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.finiteType_localizedChart (hf : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* χ.S, f.FiniteType) :
    ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ h).S, f.FiniteType := by
  obtain ⟨f, hf⟩ := hf
  have : Algebra.FinitePresentation χ.S (Localization.Away h) := IsLocalization.Away.finitePresentation h
  have hg : ((algebraMap χ.S (Localization.Away h)).comp f).FiniteType :=
    RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) hf
  exact ⟨_, hg⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart_isLocalizedChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.IsLocalizedChart χ h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ h) := by
  refine ⟨algebraMap χ.S (Localization.Away h), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ (Localization.Away h), Equiv.refl _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isLocalization_away χ h,
    fun i => rfl, fun i => rfl, ?_, rfl, ?_, rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isOpenImmersion_localizationMap χ h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.mem_range_localizationMap_iff χ h,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.globalIdealOfSpec_comap_localization χ h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.preimage_coordinateZeroLocus χ h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.finiteType_localizedChart χ h⟩
  · ext i
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData]
  · exact RingHom.ext fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk χ _ x

end

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.local_chart_of_valuation_ring (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.LocalizedCharts.{u} p :=
  fun _ χ h => ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart_isLocalizedChart χ h⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
