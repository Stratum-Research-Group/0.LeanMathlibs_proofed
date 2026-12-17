import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.Exponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.Units
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.QuotientMaps
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.mem_of_mem_support_span_singleton {R : Type u} [CommRing R] (r : R) (x : Spec (CommRingCat.of R))
    (h : x ∈ (_root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {r})).support) : r ∈ (show PrimeSpectrum R from x).asIdeal := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff, Ideal.map_span, Set.image_singleton, Scheme.zeroLocus_span,
    ← Set.image_singleton, Spec_zeroLocus_eq_zeroLocus] at h
  exact Set.singleton_subset_iff.1 ((PrimeSpectrum.mem_zeroLocus _ _).1 h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_log_chart_hom_of_quotient_map : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftExistsAtPoints.{u} p := by
  intro s X₁ X' f₁ hf₁ χ₁ L₁ γ₁ hs₁ χ' L' γ' hs' φ hφ w' hw'
  obtain ⟨-, -, ⟨fS, hfS⟩, -, hπ1, -⟩ := hs₁
  obtain ⟨-, hd', ⟨fS', hfS'⟩, -, hπ', -⟩ := hs'
  haveI := hd'
  have hcomap : X'.π.comap χ'.c = (X₁.π.comap χ₁.c).comap (Spec.map (CommRingCat.ofHom φ)) := by
    rw [hf₁.1.2.1, ← Scheme.IdealSheafData.comap_comp, hφ, Scheme.IdealSheafData.comap_comp]
  have hspan : Ideal.span {φ (Ideal.Quotient.mk _ (∏ i, χ₁.C.coord i ^ χ₁.C.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ l, χ'.C.coord l ^ χ'.C.α l)} := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq φ (X₁.π.comap χ₁.c) _ hπ1
    rw [← hcomap, hπ'] at h1
    exact SetLike.coe_injective h1.symm
  have hw2 : w' ∈ (X'.π.comap χ'.c).support := by
    rw [Scheme.IdealSheafData.support_comap]; exact hw'
  obtain ⟨J, hJ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (X'.π.comap χ'.c)
  have hJ' : J = Ideal.span {Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ l, χ'.C.coord l ^ χ'.C.α l)} := by
    have := hπ'
    rw [hJ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf] at this
    exact SetLike.coe_injective this
  rw [hJ, hJ'] at hw2
  have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.mem_of_mem_support_span_singleton _ w' hw2
  obtain ⟨h, T, u, a, hhq, huU, hTx, hT, hsupp, -, hexp, hunit⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_log_chart_hom_exponents χ' χ₁.C φ hspan
    (show PrimeSpectrum _ from w').asIdeal
  obtain ⟨S'', i1, i2, i3, q'', hq'', Φ, hc, hOI, hcomm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_log_chart_hom_units χ' χ₁.C fS hfS fS' hfS' φ
    (show PrimeSpectrum _ from w').asIdeal hq h T u a hhq huU hTx hT hsupp hexp hunit
  refine ⟨S'', i1, i2, i3, (⟨q'', hq''⟩ : PrimeSpectrum _), Φ, ?_, hOI, hcomm⟩
  change PrimeSpectrum.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S'') ⟨q'', hq''⟩ = w'
  exact PrimeSpectrum.ext hc

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.QuotientMaps
