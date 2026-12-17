import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.OpenRegularLocusGeneric
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfSmoothOverField
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothIsRegular
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace OpenRegularLocus

open IsLocalRing

theorem formallySmooth_fractionRing_of_charZero (R D : Type u) [CommRing R] [IsDomain R] [CommRing D] [IsDomain D] [Algebra R D]
    [Algebra.FiniteType R D] (hinj : Function.Injective (algebraMap R D)) [CharZero D] :
    Algebra.FormallySmooth R (FractionRing D) := by
  have hinj2 : Function.Injective (algebraMap R (FractionRing D)) := by
    rw [IsScalarTower.algebraMap_eq R D (FractionRing D)]
    exact (IsFractionRing.injective D (FractionRing D)).comp hinj
  have : FaithfulSMul R (FractionRing D) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj2
  let _ : Algebra (FractionRing R) (FractionRing D) := FractionRing.liftAlgebra R _
  have := FractionRing.isScalarTower_liftAlgebra R (FractionRing D)
  have : CharZero (FractionRing D) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective D (FractionRing D))
  have : CharZero (FractionRing R) := ⟨fun a b hab => Nat.cast_injective (R := FractionRing D)
    (by simpa only [map_natCast] using congrArg (algebraMap (FractionRing R) (FractionRing D)) hab)⟩
  have : Algebra.EssFiniteType D (FractionRing D) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing D) (nonZeroDivisors D)
  have : Algebra.EssFiniteType R (FractionRing D) := Algebra.EssFiniteType.comp R D _
  have : Algebra.EssFiniteType (FractionRing R) (FractionRing D) :=
    Algebra.EssFiniteType.of_comp R _ _
  have : Algebra.FormallySmooth (FractionRing R) (FractionRing D) :=
    Algebra.FormallySmooth.of_perfectField
  have : Algebra.FormallySmooth R (FractionRing R) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
  exact Algebra.FormallySmooth.comp R (FractionRing R) _

theorem exists_open_subset_regularLocus_of_charZero (R D : Type u) [CommRing R] [IsDomain R] [IsRegularRing R] [CommRing D]
    [IsDomain D] [Algebra R D] [Algebra.FiniteType R D] (hinj : Function.Injective (algebraMap R D))
    [CharZero D] :
    ∃ U : Set (PrimeSpectrum D), IsOpen U ∧ U.Nonempty ∧ U ⊆ GeometricallyRegularFibers.regularLocus D := by
  classical
  have : Algebra.FinitePresentation R D := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hfs := formallySmooth_fractionRing_of_charZero R D hinj
  have hsub : (⊥ : Ideal D).primeCompl = nonZeroDivisors D := by
    ext x
    rw [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero, Ideal.mem_bot]
  have : IsLocalization (⊥ : Ideal D).primeCompl (FractionRing D) := by
    rw [hsub]; infer_instance
  have : Algebra.IsSmoothAt R (⊥ : Ideal D) := Algebra.FormallySmooth.of_equiv
    ((IsLocalization.algEquiv (⊥ : Ideal D).primeCompl (FractionRing D)
      (Localization.AtPrime (⊥ : Ideal D))).restrictScalars R)
  obtain ⟨e, he, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R (⊥ : Ideal D)
  have hreg : IsRegularRing (Localization.Away e) := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularRing_of_smooth (R := R)
  refine ⟨PrimeSpectrum.basicOpen e, (PrimeSpectrum.basicOpen e).isOpen,
    ⟨⟨⊥, Ideal.isPrime_bot⟩, he⟩, ?_⟩
  intro y hy
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hy
  have hdisj : Disjoint (Submonoid.powers e : Set D) (y.asIdeal : Set D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hy (y.isPrime.mem_of_pow_mem n hn)
  let y1 : Ideal (Localization.Away e) := y.asIdeal.map (algebraMap D _)
  have : y1.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ _ y.isPrime hdisj
  have hy1 : y1.comap (algebraMap D (Localization.Away e)) = y.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers e) _ y.isPrime hdisj
  exact GeometricallyRegularFibers.RegularLocusOpen.isRegularLocalRing_atPrime_of_isLocalization (Submonoid.powers e) y.asIdeal y1 hy1
    (IsRegularRing.isRegularLocalRing_localization y1)

end OpenRegularLocus
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
