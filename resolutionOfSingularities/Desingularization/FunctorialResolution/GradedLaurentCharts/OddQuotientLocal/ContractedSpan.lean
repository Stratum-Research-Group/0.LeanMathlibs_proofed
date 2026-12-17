import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.HomogeneousColon
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.ContractedSpan
universe u

section

open AddMonoidAlgebra IsLocalRing

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.map_divisorIdeal_eq_span_oddGenerator {Dset : Finset (Fin r)} (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hD : D ∈ Dset)
    (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) {P : Ideal R} [hPp : P.IsPrime]
    (hIle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ P) {z : R} (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R)
    (hloc : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) z})
    (hprime : (Ideal.span {algebraMap R (Localization.AtPrime P) z}).IsPrime) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) z} := by
  set alg := algebraMap R (Localization.AtPrime P)
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    obtain ⟨N, hN, c, hcR, M, heq⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_iff_exists_mul_pow hc hπ D (hu D hD) f).1 hf
    rw [Ideal.mem_comap]
    have huR : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu D hD⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R :=
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_oddIdeal_of_homogeneous _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single (Pi.single D 1) 1) (by simp)
    have h1 : alg (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu D hD⟩ * ⟨c, hcR⟩) ∈ Ideal.span {alg z} := by
      rw [← hloc, map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ huR)
    have e : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu D hD⟩ * ⟨c, hcR⟩ : R) = f ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement hπ ^ M := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement]
      rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_eq_pow, heq]
    rw [e, map_mul, map_pow, map_pow] at h1
    rcases hprime.mem_or_mem h1 with h2 | h2
    · exact hprime.mem_of_pow_mem N h2
    · exfalso
      have h3 := hprime.mem_of_pow_mem M h2
      rw [← Set.image_singleton, ← Ideal.map_span] at h3
      obtain ⟨hz1, hz2, hz3⟩ := hz
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.not_exists_notMem_mul_piElement_mem_span hc hπ hD hu hroot hIle hz2 hz3 ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.algebraMap_mem_map_localization_iff P _ _).1 h3)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.oddIdeal_le_divisorIdeal hD hu hroot (Ideal.subset_span hz))

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan (P : Ideal R) [P.IsPrime] (z : R) : Ideal R :=
  (Ideal.span {algebraMap R (Localization.AtPrime P) z}).comap (algebraMap R (Localization.AtPrime P))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan_le {P : Ideal R} [hPp : P.IsPrime] {z : R} (hprime : (Ideal.span {algebraMap R (Localization.AtPrime P) z}).IsPrime) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z ≤ P := by
  intro x hx
  by_contra hxP
  have hu := IsLocalization.map_units (Localization.AtPrime P) (⟨x, hxP⟩ : P.primeCompl)
  exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isHomogeneousIdeal_contractedSpan (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {P : Ideal R} [hPp : P.IsPrime] {z : R} {n : Fin r → ℤ}
    (hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n) (hprime : (Ideal.span {algebraMap R (Localization.AtPrime P) z}).IsPrime) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z) := by
  have hpp : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z).IsPrime := Ideal.comap_isPrime _ _
  set p' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z)
  have hp' : p'.IsPrime := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_isPrime hR hpp
  have hp'le : p' ≤ P := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_le hR _).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan_le hprime)
  have hzp : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z := by
    show algebraMap R _ z ∈ _; exact Ideal.mem_span_singleton_self _
  have hzp' : z ∈ p' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_largestHomogeneousSubideal hR hz hzp
  have hdisj : Disjoint (P.primeCompl : Set R) p' := by
    rw [Set.disjoint_left]; intro x hx hx'; exact hx (hp'le hx')
  have hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z ≤ p' := by
    have h1 : Ideal.span {algebraMap R (Localization.AtPrime P) z} ≤ p'.map (algebraMap R _) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.mem_map_of_mem _ hzp'
    have h2 := Ideal.comap_mono (f := algebraMap R (Localization.AtPrime P)) h1
    have h3 := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl (Localization.AtPrime P) hp' hdisj
    rw [Ideal.under_def] at h3
    rwa [h3] at h2
  have heq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z = p' := le_antisymm hle (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_le hR _)
  rw [heq]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousIdeal_largestHomogeneousSubideal hR _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_contractedSpan {P : Ideal R} [hPp : P.IsPrime] {z : R} {J : Ideal R}
    (hJ : J.map (algebraMap R (Localization.AtPrime P)) = Ideal.span {algebraMap R (Localization.AtPrime P) z}) :
    J ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan, ← hJ]; exact Ideal.le_comap_map

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan_mem_minimalPrimes {P : Ideal R} [hPp : P.IsPrime] {z : R} {J : Ideal R}
    (hprime : (Ideal.span {algebraMap R (Localization.AtPrime P) z}).IsPrime)
    (hJ : J.map (algebraMap R (Localization.AtPrime P)) = Ideal.span {algebraMap R (Localization.AtPrime P) z}) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z ∈ J.minimalPrimes := by
  refine ⟨⟨Ideal.comap_isPrime _ _, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_contractedSpan hJ⟩, fun q ⟨hq, hJq⟩ hqle => ?_⟩
  have hqP : q ≤ P := hqle.trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan_le hprime)
  have hdisj : Disjoint (P.primeCompl : Set R) q := by
    rw [Set.disjoint_left]; intro x hx hx'; exact hx (hqP hx')
  have h1 : Ideal.span {algebraMap R (Localization.AtPrime P) z} ≤ q.map (algebraMap R _) := by
    rw [← hJ]; exact Ideal.map_mono hJq
  have h2 := Ideal.comap_mono (f := algebraMap R (Localization.AtPrime P)) h1
  have h3 := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl (Localization.AtPrime P) hq hdisj
  rw [Ideal.under_def] at h3
  rwa [h3] at h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement_notMem_contractedSpan {Dset : Finset (Fin r)} (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hD : D ∈ Dset)
    (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) {P : Ideal R} [hPp : P.IsPrime]
    (hIle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ P) {z : R} (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement hπ ∉ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z := by
  intro h
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan, Ideal.mem_comap, ← Set.image_singleton, ← Ideal.map_span] at h
  obtain ⟨hz1, hz2, hz3⟩ := hz
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.not_exists_notMem_mul_piElement_mem_span hc hπ hD hu hroot hIle hz2 hz3 ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.algebraMap_mem_map_localization_iff P _ _).1 h)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.ContractedSpan
