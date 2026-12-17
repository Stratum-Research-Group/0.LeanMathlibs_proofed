import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorBase.WittVectorInstances
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem isUnit_natCast_of_prime_ne (hB : FrobeniusLiftBase Λ p κ red s t φ) (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) : IsUnit (q : Λ) := by
  by_contra h
  have hm : (q : Λ) ∈ IsLocalRing.maximalIdeal Λ := h
  rw [← hB.red_ker, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero_iff κ p] at hm
  exact hqp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).1 hm).symm

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances
