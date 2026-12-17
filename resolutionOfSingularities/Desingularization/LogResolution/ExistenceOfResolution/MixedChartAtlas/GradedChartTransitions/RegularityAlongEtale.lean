import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularityDefs
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothIsRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAlongEtale
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.regularAscendsAlongEtale : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularAscendsAlongEtale.{u} := by
  intro R A _ _ f hf he hR
  let _ := f.toAlgebra
  have : Algebra.FormallyEtale R A := hf
  have : Algebra.EssFiniteType R A := he
  let B := Algebra.EssFiniteType.subalgebra R A
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Algebra.EssFiniteType.submonoid R A) A inferInstance
  rw [isRegularRing_iff]
  intro Q _
  let q := Q.comap (algebraMap B A)
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have : IsScalarTower R B (Localization.AtPrime Q) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocalization.AtPrime (Localization.AtPrime Q) q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.EssFiniteType.submonoid R A) (Localization.AtPrime Q) Q
  let e : Localization.AtPrime q ≃ₐ[B] Localization.AtPrime Q :=
    IsLocalization.algEquiv q.primeCompl _ _
  have : Algebra.FormallyEtale R (Localization.AtPrime Q) :=
    Algebra.FormallyEtale.comp R A (Localization.AtPrime Q)
  have : Algebra.IsSmoothAt R q := Algebra.FormallySmooth.of_equiv (e.restrictScalars R).symm
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_isSmoothAt (R := R) (S := B) q inferInstance
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.mvPolynomialIsRegular : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MvPolynomialIsRegular.{u} := fun _ _ _ _ => inferInstance

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAlongEtale
