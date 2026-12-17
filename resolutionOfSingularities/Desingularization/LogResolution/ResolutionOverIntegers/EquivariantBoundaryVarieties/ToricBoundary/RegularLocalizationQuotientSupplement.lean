import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.EtaleInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FacePolyProjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularLocalizationQuotient
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularLocalizationQuotientSupplement
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.etale_quotient (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B] (I : Ideal A) :
    Algebra.Etale (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
  Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm

section
variable {S : Type u} [CommRing S] (z : Ideal S) [z.IsPrime] (J : Ideal S) (hJ : J ≤ z)
include hJ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.ringKrullDim_localization_quotient :
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isPrime_map_quotient_mk z J hJ
    ringKrullDim (Localization.AtPrime z ⧸ J.map (algebraMap S (Localization.AtPrime z))) =
      (z.map (Ideal.Quotient.mk J)).height := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isPrime_map_quotient_mk z J hJ
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isLocalization_localization_quotient z J hJ
  exact IsLocalization.AtPrime.ringKrullDim_eq_height _ _

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularLocalizationQuotientSupplement
