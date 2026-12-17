import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.StalkIsomorphism
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.NormalizationOverLocalizedIntegers
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.isDomain_uliftInt : IsDomain (ULift.{u} ℤ) :=
  Function.Injective.isDomain (ULift.ringEquiv (R := ℤ)).toRingHom ULift.ringEquiv.injective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.ne_zero_of_mem_primeToSubmonoid (p : ℕ) [Fact p.Prime] {x : ULift.{u} ℤ} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) :
    x ≠ 0 := by
  rintro rfl
  have h : IsUnit ((Int.castRingHom (ZMod p)) (ULift.ringEquiv (0 : ULift.{u} ℤ))) := hx
  simp at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.primeToSubmonoid_le_nonZeroDivisors (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p ≤ nonZeroDivisors (ULift.{u} ℤ) :=
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.isDomain_uliftInt.{u}
  fun _ hx => mem_nonZeroDivisors_of_ne_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.ne_zero_of_mem_primeToSubmonoid p hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.isDomain_localizedIntegers (p : ℕ) [Fact p.Prime] : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.isDomain_uliftInt.{u}
  IsLocalization.isDomain_localization (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.primeToSubmonoid_le_nonZeroDivisors p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.charZero_localizedIntegers (p : ℕ) [Fact p.Prime] : CharZero (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := by
  haveI : CharZero (ULift.{u} ℤ) := ⟨fun a b h => by simpa using congrArg ULift.down h⟩
  exact charZero_of_injective_algebraMap (IsLocalization.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.primeToSubmonoid_le_nonZeroDivisors p))

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.NormalizationOverLocalizedIntegers
