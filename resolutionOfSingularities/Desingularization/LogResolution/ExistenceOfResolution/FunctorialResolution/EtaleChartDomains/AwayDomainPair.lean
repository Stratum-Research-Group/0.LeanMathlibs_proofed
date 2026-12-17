import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.StrictDropChart
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.PrimesOfLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.ChartPairs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.EtaleDeformationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.StrictChartExistence
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.NaturalChartTranslation
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.CotangentIndependence
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.SpanPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.AwayDomainPair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.exists_away_domain_pair {S : Type u} [CommRing S] {n : ℕ} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Q : Ideal S) [hQ : Q.IsPrime]
    (hp : (p : S) ∈ Q) :
    ∃ G : S, G ∉ Q ∧ (∀ i, C.coord i ∉ Q → C.coord i ∣ G) ∧
      ∀ i, C.coord i ∈ Q → ((Ideal.span {(p : S), C.coord i}).map (algebraMap S (Localization.Away G))).IsPrime := by
  have hN : IsNoetherianRing S := by
    let _ := C.τ.toAlgebra
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.logChart_instances C).2.2.1
  have hh : ∀ i, ∃ h : S, h ∉ Q ∧ (C.coord i ∉ Q → C.coord i ∣ h) ∧ (C.coord i ∈ Q → ∀ g : S, h ∣ g → g ∉ Q →
      ((Ideal.span {(p : S), C.coord i}).map (algebraMap S (Localization.Away g))).IsPrime) := by
    intro i
    by_cases ht : C.coord i ∈ Q
    · obtain ⟨h, hQh, H⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isPrime_map_away_of_isPrime_atPrime Q _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.map_span_p_coord_isPrime p C Q i hp ht)
      exact ⟨h, hQh, fun h' => absurd ht h', fun _ g hg gQ => H g hg gQ _⟩
    · exact ⟨C.coord i, ht, fun _ => dvd_rfl, fun h' => absurd h' ht⟩
  choose H hHQ hH1 hH2 using hh
  have hG : ∏ i, H i ∉ Q := by
    have : ∏ i, H i ∈ Q.primeCompl := Submonoid.prod_mem _ (fun i _ => hHQ i)
    exact this
  exact ⟨∏ i, H i, hG, fun i hi => (hH1 i hi).trans (Finset.dvd_prod_of_mem H (Finset.mem_univ i)),
    fun i hi => hH2 i hi _ (Finset.dvd_prod_of_mem H (Finset.mem_univ i)) hG⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.isDomain_away_quotient {S : Type u} [CommRing S] (G r : S) (Q : Ideal S) (hGQ : G ∉ Q) (hrQ : r ∈ Q) [hQ : Q.IsPrime]
    (hd : IsDomain (S ⧸ Ideal.span {r})) :
    IsDomain (Localization.Away G ⧸ Ideal.span {algebraMap S (Localization.Away G) r}) := by
  have hP : (Ideal.span {r}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hd
  have hdisj : Disjoint (↑(Submonoid.powers G) : Set S) ↑(Ideal.span {r}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hGQ (hQ.mem_of_pow_mem k (Ideal.span_le.2 (Set.singleton_subset_iff.2 hrQ) hk))
  have h := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers G) (Localization.Away G) _ hP hdisj
  rw [Ideal.map_span, Set.image_singleton] at h
  exact (Ideal.Quotient.isDomain_iff_prime _).2 h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.AwayDomainPair
