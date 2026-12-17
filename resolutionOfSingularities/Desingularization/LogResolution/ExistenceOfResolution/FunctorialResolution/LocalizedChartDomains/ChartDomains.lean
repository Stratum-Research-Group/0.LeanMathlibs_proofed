import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.AwayLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.QuotientRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.ChartDomains
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.localized_chart_domain : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomain.{u} p := by
  intro s X χ L γ hχ S'' _ _ _ w hz
  obtain ⟨f0, hf0⟩ := hχ.2.2.1
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have hft : ((algebraMap χ.S S'').comp f0).FiniteType :=
    RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 inferInstance) hf0
  have : IsNoetherianRing S'' := by
    let := ((algebraMap χ.S S'').comp f0).toAlgebra
    have : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S'' := hft
    exact Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S''
  let F : S'' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p
  let w' : PrimeSpectrum (S'' ⧸ Ideal.span {F}) := w
  let Q : Ideal S'' := w'.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {F}))
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hmemQ : ∀ a : S'', Ideal.Quotient.mk (Ideal.span {F}) a ∈ w'.asIdeal ↔ a ∈ Q := fun a => Iff.rfl
  obtain ⟨l, hl, hlw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.exists_coordinate_mem_of_mem_support X χ L γ hχ S'' w hz
  have hFQ : F ∈ Q := by
    have h0 : Ideal.Quotient.mk (Ideal.span {F}) F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [← hmemQ, h0]
    exact zero_mem _
  have hpQ : ((p : ℕ) : S'') ∈ Q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.prime_mem_of_coordinate_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'') Q hFQ hl hlw
  have hregE : IsRegularLocalRing (Localization.AtPrime w'.asIdeal) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.isRegularLocalRing_atPrime_of_stalk
    have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').et
    have : IsLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').Domain :=
      (inferInstance : IsLocallyNoetherian (Spec (CommRingCat.of (S'' ⧸ Ideal.span {F}))))
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isRegularLocalRing_stalk_of_etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').c w (X.crs.2.2.2.2.1 _)
  let P1 : Ideal (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) := Q.map (Ideal.Quotient.mk _)
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')})) ≤ Q := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
    exact hpQ
  have hP1 : P1.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hmem1 : ∀ a : S'', Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')}) a ∈ P1 ↔ a ∈ Q := fun a => by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      sup_eq_left.2 hker]
  have hreg1 : IsRegularLocalRing (Localization.AtPrime P1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.isRegularLocalRing_atPrime_quotient_prime (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.intCast_finiteType_quotient_prime ⟨_, hft⟩) P1
  obtain ⟨h1, h1Q, H1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.exists_isDomain_away_quotient ((p : ℕ) : S'') P1 inferInstance
  obtain ⟨h2, h2Q, H2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.exists_isDomain_away_quotient F w'.asIdeal inferInstance
  rw [hmem1] at h1Q
  rw [hmemQ] at h2Q
  have hgQ : h1 * h2 ∉ Q := fun h => (hQ.mem_or_mem h).elim h1Q h2Q
  have hd1 := H1 (h1 * h2) (dvd_mul_right _ _) (by rw [hmem1]; exact hgQ)
  have hd2 := H2 (h1 * h2) (dvd_mul_left _ _) (by rw [hmemQ]; exact hgQ)
  set G := h1 * h2 with hG
  have hFF : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away G)).equation p = algebraMap S'' (Localization.Away G) F := by
    show _ = algebraMap S'' (Localization.Away G) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ (Localization.Away G), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining χ S'', ← IsScalarTower.algebraMap_apply]
  have hA : @IsLocalization.Away _ _ G (Localization.Away G) _
      (algebraMap S'' (Localization.Away G)).toAlgebra := by
    rw [toAlgebra_algebraMap]
    exact Localization.isLocalization
  have hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isLocalization_away_quotient G F (algebraMap S'' (Localization.Away G)) hA _ hFF
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S'' (Localization.Away G)) (Ideal.quotientMap_comp_mk _)
  let := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S'' (Localization.Away G)).toAlgebra
  have hdisj : Disjoint
      (↑(Submonoid.powers (Ideal.Quotient.mk (Ideal.span {F}) G)) : Set (S'' ⧸ Ideal.span {F}))
      ↑w'.asIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hgQ ((hmemQ _).1 (w'.isPrime.mem_of_pow_mem k hk))
  let w₂ : PrimeSpectrum (Localization.Away G ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ (Localization.Away G)).equation p}) :=
    ⟨w'.asIdeal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S'' (Localization.Away G)),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {F}) G)) _
        w'.asIdeal inferInstance hdisj⟩
  refine ⟨G, w₂, ?_, ?_, ?_, ?_⟩
  · apply PrimeSpectrum.ext
    change Ideal.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S'' (Localization.Away G))
      (w'.asIdeal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.localizationQuotientMap χ S'' (Localization.Away G))) = w'.asIdeal
    exact IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {F}) G)) _ inferInstance hdisj
  · exact IsOpenImmersion.of_isLocalization (Ideal.Quotient.mk (Ideal.span {F}) G)
  · rw [map_natCast] at hd1
    exact hd1
  · rw [hFF]
    exact hd2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.ChartDomains
