import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundary
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {R : Subalgebra k K} [IsLocalRing R] {S : Type u} [CommRing S] (σ : S →+* K) (h : ∀ x, σ x ∈ R)

theorem isUnit_apply_primeCompl (y : (comapMaximalIdeal σ h).primeCompl) : IsUnit (σ y) :=
  isUnit_iff_ne_zero.2 ((not_mem_comapMaximalIdeal_iff σ h y).1 y.2).2.1

noncomputable def localizationLift : Localization.AtPrime (comapMaximalIdeal σ h) →+* K :=
  IsLocalization.lift (M := (comapMaximalIdeal σ h).primeCompl) (S := Localization.AtPrime (comapMaximalIdeal σ h)) (isUnit_apply_primeCompl σ h)

theorem localizationLift_algebraMap (x : S) : localizationLift σ h (algebraMap S _ x) = σ x := IsLocalization.lift_eq _ _

noncomputable def quotientLift (F : S) (hF : σ F = 0) :
    Localization.AtPrime (comapMaximalIdeal σ h) ⧸ Ideal.span {algebraMap S (Localization.AtPrime (comapMaximalIdeal σ h)) F} →+* K :=
  Ideal.Quotient.lift _ (localizationLift σ h) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, localizationLift_algebraMap, hF, mul_zero])

theorem quotientLift_mk (F : S) (hF : σ F = 0) (o : Localization.AtPrime (comapMaximalIdeal σ h)) :
    quotientLift σ h F hF (Ideal.Quotient.mk _ o) = localizationLift σ h o := rfl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
