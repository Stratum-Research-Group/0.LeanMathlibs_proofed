import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.IntegralDomain

universe u

namespace LargeCharacteristic.Mixed

theorem genericLogInv1Small_isRegularRing_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    [IsRegularRing R] : IsRegularRing S :=
  IsRegularRing.of_ringEquiv e

theorem genericLogInv1Small_infinite_of_residueField {S : Type u} [CommRing S] [IsDomain S] (𝔮 : Ideal S)
    [𝔮.IsPrime] (hinf : Infinite 𝔮.ResidueField) : Infinite S := by
  by_contra hS
  rw [not_infinite_iff_finite] at hS
  have : Finite (S ⧸ 𝔮) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : 𝔮.IsMaximal := Ideal.Quotient.maximal_of_isField 𝔮 (Finite.isField_of_domain (S ⧸ 𝔮))
  have : Finite 𝔮.ResidueField :=
    Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField 𝔮).surjective
  exact not_finite 𝔮.ResidueField

theorem genericLogInv1Small_residueField_infinite_of_surjective {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain S] (f : R →+* S) (hf : Function.Surjective f) [(RingHom.ker f).IsPrime] (𝔮 : Ideal S) [𝔮.IsPrime]
    (hinf : Infinite 𝔮.ResidueField) : Infinite (RingHom.ker f).ResidueField := by
  have : Infinite S := genericLogInv1Small_infinite_of_residueField 𝔮 hinf
  have : Infinite (R ⧸ RingHom.ker f) :=
    Infinite.of_injective _ (RingHom.quotientKerEquivOfSurjective hf).symm.injective
  exact Infinite.of_injective _ (Ideal.injective_algebraMap_quotient_residueField (RingHom.ker f))

end LargeCharacteristic.Mixed

