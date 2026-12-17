import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GeometricRegularityCriteria
universe u

open TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity

theorem isRegularRing_of_isLocalization {A : Type u} (B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] [IsRegularRing A] : IsRegularRing B := by
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  rw [isRegularRing_iff]
  intro Q _
  have : IsLocalization.AtPrime (Localization.AtPrime Q) (Q.comap (algebraMap A B)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime Q) Q
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv (Q.comap (algebraMap A B)).primeCompl
    (Localization.AtPrime (Q.comap (algebraMap A B))) (Localization.AtPrime Q)).toRingEquiv

theorem regularTensorRationalFunctionField : RegularTensorRationalFunctionField.{u} := by
  intro F S _ _ _ n hS
  let D := MvPolynomial (Fin n) F
  let E1 := FractionRing D
  have h0 : IsRegularRing (D ⊗[F] S) :=
    IsRegularRing.of_ringEquiv
      ((MvPolynomial.scalarRTensorAlgEquiv (R := F) (N := S) (σ := Fin n)).symm.toRingEquiv.trans
        (Algebra.TensorProduct.comm F S D).toRingEquiv)
  have h1 : IsRegularRing ((D ⊗[F] S) ⊗[D] E1) :=
    isRegularRing_of_isLocalization _ (Algebra.algebraMapSubmonoid (D ⊗[F] S) (nonZeroDivisors D))
  exact IsRegularRing.of_ringEquiv ((Algebra.TensorProduct.comm D (D ⊗[F] S) E1).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange F D E1 E1 S).toRingEquiv)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity
