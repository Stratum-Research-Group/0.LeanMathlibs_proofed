import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace IntegerLocalization
variable (p : ℕ) [Fact p.Prime]

abbrev primeIdeal : Ideal ℤ := Ideal.span {(p : ℤ)}

instance instIsPrimePrimeIdeal : (primeIdeal p).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).2
    (Nat.prime_iff_prime_int.mp Fact.out)

theorem primeIdeal_ne_bot : primeIdeal p ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem map_intPrimeToSubmonoid :
    (intPrimeToSubmonoid.{u} p).map (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) = (primeIdeal p).primeCompl := by
  ext n
  simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨m, hm, rfl⟩ hd
    have hu : IsUnit ((m.down : ℤ) : ZMod p) := hm
    have h0 : ((m.down : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
    rw [h0] at hu
    exact not_isUnit_zero hu
  · intro h
    refine ⟨ULift.up n, ?_, rfl⟩
    show IsUnit ((n : ℤ) : ZMod p)
    rw [isUnit_iff_ne_zero]
    intro h0
    exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)

theorem isLocalization_primeCompl (inst : Algebra ℤ (intLocalizationAtPrime.{u} p)) :
    @IsLocalization ℤ _ (primeIdeal p).primeCompl (intLocalizationAtPrime.{u} p) _ inst := by
  have h := IsLocalization.isLocalization_of_base_ringEquiv (intPrimeToSubmonoid.{u} p) (intLocalizationAtPrime.{u} p)
    (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ)
  rw [map_intPrimeToSubmonoid] at h
  convert h
  exact Subsingleton.elim _ _

instance instAtPrime : IsLocalization.AtPrime (intLocalizationAtPrime.{u} p) (primeIdeal p) := isLocalization_primeCompl p _

end IntegerLocalization

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization

instance instIsDomainLocalizationAtPrime (p : ℕ) [Fact p.Prime] : IsDomain (intLocalizationAtPrime.{u} p) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (R := ℤ) (M := (primeIdeal p).primeCompl) (intLocalizationAtPrime.{u} p)
    (Ideal.primeCompl_le_nonZeroDivisors _)

instance instIsDiscreteValuationRingLocalizationAtPrime (p : ℕ) [Fact p.Prime] : IsDiscreteValuationRing (intLocalizationAtPrime.{u} p) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (primeIdeal_ne_bot p) (intLocalizationAtPrime.{u} p)

instance instCharZeroLocalizationAtPrime (p : ℕ) [Fact p.Prime] : CharZero (intLocalizationAtPrime.{u} p) :=
  charZero_of_injective_algebraMap
    (IsLocalization.injective (intLocalizationAtPrime.{u} p) (Ideal.primeCompl_le_nonZeroDivisors (primeIdeal p)))

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
