import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularLocusCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteQuasiExcellent
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace OpenRegularLocus

open IsLocalRing

theorem isRegularLocalRing_localization_bot (D : Type u) [CommRing D] [IsDomain D] :
    IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal D)) := by
  have hsub : (⊥ : Ideal D).primeCompl = nonZeroDivisors D := by
    ext x
    rw [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero, Ideal.mem_bot]
  have : IsLocalization (⊥ : Ideal D).primeCompl (FractionRing D) := by
    rw [hsub]; infer_instance
  let e := (IsLocalization.algEquiv (⊥ : Ideal D).primeCompl (FractionRing D)
      (Localization.AtPrime (⊥ : Ideal D))).toRingEquiv
  have : IsRegularLocalRing (FractionRing D) := inferInstance
  exact IsRegularLocalRing.of_ringEquiv e

theorem exists_open_subset_regularLocus_of_charP (p : ℕ) [Fact p.Prime] (R D : Type u) [CommRing R] [IsNoetherianRing R] [CharP R p]
    (hR : (frobenius R p).Finite) [CommRing D] [IsDomain D] [CharP D p] [Algebra R D] [Algebra.FiniteType R D] :
    ∃ U : Set (PrimeSpectrum D), IsOpen U ∧ U.Nonempty ∧ U ⊆ GeometricallyRegularFibers.regularLocus D := by
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing R D
  have hD : (frobenius D p).Finite :=
    GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.frobenius_finite_of_finiteType (algebraMap R D) (RingHom.finiteType_algebraMap.2 inferInstance) hR
  exact ⟨GeometricallyRegularFibers.regularLocus D, GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.isOpen_regularLocus_of_frobenius_finite hD, ⟨⟨⊥, Ideal.isPrime_bot⟩, isRegularLocalRing_localization_bot D⟩, le_rfl⟩

end OpenRegularLocus
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
