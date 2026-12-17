import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ComponentSetting
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.PrimeCoordinateFactorization

theorem prime_of_mem_maximalIdeal_of_notMem_sq {A : Type u} [CommRing A] [IsRegularLocalRing A] {x : A}
    (hx : x ∈ maximalIdeal A) (hx2 : x ∉ maximalIdeal A ^ 2) : Prime x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (Submodule.zero_mem _)
  haveI := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hx hx2
  have hdom : IsDomain (A ⧸ Ideal.span ({x} : Set A)) := inferInstance
  exact (Ideal.span_singleton_prime hx0).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hdom)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.PrimeCoordinateFactorization
