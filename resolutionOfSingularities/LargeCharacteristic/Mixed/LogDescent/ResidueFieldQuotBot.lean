import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

def residueFieldQuotBot_equiv {A : Type u} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    𝔭.ResidueField ≃+* (⊥ : Ideal (A ⧸ 𝔭)).ResidueField :=
  (IsLocalization.algEquiv (R := A ⧸ 𝔭) (nonZeroDivisors (A ⧸ 𝔭)) (S := 𝔭.ResidueField)
    (⊥ : Ideal (A ⧸ 𝔭)).ResidueField).toRingEquiv

theorem residueFieldQuotBot_infinite {A : Type u} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime]
    (hinf : Infinite 𝔭.ResidueField) : Infinite (⊥ : Ideal (A ⧸ 𝔭)).ResidueField :=
  Infinite.of_injective _ (residueFieldQuotBot_equiv 𝔭).injective

end LargeCharacteristic.Mixed

