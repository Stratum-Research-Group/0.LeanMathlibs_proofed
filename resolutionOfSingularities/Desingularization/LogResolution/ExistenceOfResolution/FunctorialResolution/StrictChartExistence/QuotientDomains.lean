import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.FormallyEtaleCharts
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.QuotientFiniteType
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.RegularQuotientModP
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.QuotientRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.QuotientDomains

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.isDomain_of_prime_eq {S : Type*} [CommRing S] (a : ℕ) (z z' : Ideal S) [z.IsPrime] [z'.IsPrime] (h : z' = z)
    (hd : IsDomain (Localization.AtPrime z' ⧸ Ideal.span {((a : ℕ) : Localization.AtPrime z')})) :
    IsDomain (Localization.AtPrime z ⧸ Ideal.span {((a : ℕ) : Localization.AtPrime z)}) := by
  subst h
  exact hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.isDomain_localization_quotient_p {n : ℕ} {S : Type u} [CommRing S] (p : ℕ) [Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (hft : (Int.castRingHom (S ⧸ Ideal.span {(p : S)})).FiniteType) (z : Ideal S) [z.IsPrime]
    (hpz : (p : S) ∈ z) (hxz : ∀ i ∈ C.xs, C.coord i ∈ z) :
    IsDomain (Localization.AtPrime z ⧸ Ideal.span {((p : ℕ) : Localization.AtPrime z)}) := by
  obtain ⟨hz, hreg, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.regular_localization_quotient_p p C hft z hpz hxz
  set Q := z.map (Ideal.Quotient.mk (Ideal.span {(p : S)})) with hQ
  haveI := hz
  haveI := hreg
  have hdQ : IsDomain (Localization.AtPrime Q) := inferInstance
  have hzQ : Q.comap (Ideal.Quotient.mk (Ideal.span {(p : S)})) = z := by
    rw [hQ, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left, Ideal.span_le, Set.singleton_subset_iff]
    exact hpz
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.isDomain_of_prime_eq p z _ hzQ ?_
  set φ := Localization.localRingHom (Q.comap (Ideal.Quotient.mk (Ideal.span {(p : S)}))) Q
    (Ideal.Quotient.mk (Ideal.span {(p : S)})) rfl with hφ
  have hsurj : Function.Surjective φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.localRingHom_quotient_surjective (p : S) Q
  have hker : RingHom.ker φ = Ideal.span {((p : ℕ) : Localization.AtPrime
      (Q.comap (Ideal.Quotient.mk (Ideal.span {(p : S)}))))} := by
    refine le_antisymm ?_ ?_
    · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientRegularity.ker_localRingHom_quotient_le_span (p : S) Q
      simpa only [map_natCast] using this
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_natCast]
      rw [← map_natCast (algebraMap (S ⧸ Ideal.span {(p : S)}) (Localization.AtPrime Q)),
        ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : S)})), Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_span_singleton_self _), map_zero]
  let e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact Function.Injective.isDomain e.toRingHom e.injective

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.QuotientDomains
