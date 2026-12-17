import Foliation.AllRanks.Local.Slicing.TransversalSplitting
import Foliation.AllRanks.Local.Slicing.JacobianCriterionFibre
import Foliation.AllRanks.Local.Slicing.ChartCompletionFlat
import Foliation.AllRanks.Local.Slicing.LocalizeIndEtale

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} (C : RationalChart D)

theorem isPrime_ttI : C.epsKernel.IsPrime := RingHom.ker_isPrime _

instance instIsPrimeTtI : C.epsKernel.IsPrime := isPrime_ttI C

noncomputable abbrev algebraChartLocalization : Algebra C.R (chartLocalizationAtCentre C) :=
  (Subalgebra.inclusion (le_localizationAt C.R C.epsKernel (isPrime_ttI C))).toRingHom.toAlgebra

theorem isLocalization_Rtt : letI := algebraChartLocalization C; IsLocalization.AtPrime (chartLocalizationAtCentre C) C.epsKernel :=
  isLocalization_localizationAt C.R C.epsKernel (isPrime_ttI C)

theorem isRegularLocalRing_Rtt (hH : IsHenselizationAtOrigin C.κ C.R C.vars) : IsRegularLocalRing (chartLocalizationAtCentre C) := by
  haveI := chartRing_isRegularLocalRing C hH
  exact isRegularLocalRing_localizationAt C.R C.epsKernel (isPrime_ttI C)

variable {C} (cmp : C.R →+* ChartCompletion C) (epsh : ChartCompletion C →+* Ω)

noncomputable def chartToLocalizedCompletion : C.R →+* localizedCompletion C epsh := (algebraMap (ChartCompletion C) (localizedCompletion C epsh)).comp cmp

theorem chartToLocalizedCompletion_apply (z : C.R) : chartToLocalizedCompletion cmp epsh z = algebraMap (ChartCompletion C) (localizedCompletion C epsh) (cmp z) := rfl

theorem completionMap_notMem_ker {z : C.R} (hz : z ∉ C.epsKernel) (heps : ∀ z, epsh (cmp z) = C.toAmbient z) : cmp z ∉ RingHom.ker epsh := by
  intro h
  apply hz
  show C.toAmbient z = 0
  rw [← heps z]; exact h

theorem isUnit_chartToLocalizedCompletion (heps : ∀ z, epsh (cmp z) = C.toAmbient z) (y : C.epsKernel.primeCompl) : IsUnit (chartToLocalizedCompletion cmp epsh y) := by
  haveI : IsLocalization.AtPrime (localizedCompletion C epsh) (RingHom.ker epsh) := isLocalization_powerSeriesLocalization (k := k) (RingHom.ker epsh)
  exact IsLocalization.map_units (localizedCompletion C epsh) (⟨cmp y, completionMap_notMem_ker cmp epsh y.2 heps⟩ : (RingHom.ker epsh).primeCompl)

noncomputable def chartLocalizationToLocalizedCompletion (heps : ∀ z, epsh (cmp z) = C.toAmbient z) : chartLocalizationAtCentre C →+* localizedCompletion C epsh :=
  letI := algebraChartLocalization C
  haveI : IsLocalization.AtPrime (chartLocalizationAtCentre C) C.epsKernel := isLocalization_Rtt C
  IsLocalization.lift (M := C.epsKernel.primeCompl) (S := chartLocalizationAtCentre C) (isUnit_chartToLocalizedCompletion cmp epsh heps)

theorem chartLocalizationToLocalizedCompletion_algebraMap (heps : ∀ z, epsh (cmp z) = C.toAmbient z) (z : C.R) :
    chartLocalizationToLocalizedCompletion cmp epsh heps ⟨z, le_localizationAt C.R C.epsKernel (isPrime_ttI C) z.2⟩ = chartToLocalizedCompletion cmp epsh z := by
  letI := algebraChartLocalization C
  haveI : IsLocalization.AtPrime (chartLocalizationAtCentre C) C.epsKernel := isLocalization_Rtt C
  exact IsLocalization.lift_eq (M := C.epsKernel.primeCompl) (S := chartLocalizationAtCentre C) (isUnit_chartToLocalizedCompletion cmp epsh heps) z

theorem isLocalHom_chartLocalizationToLocalizedCompletion (heps : ∀ z, epsh (cmp z) = C.toAmbient z) : IsLocalHom (chartLocalizationToLocalizedCompletion cmp epsh heps) := by
  letI := algebraChartLocalization C
  haveI hL : IsLocalization.AtPrime (chartLocalizationAtCentre C) C.epsKernel := isLocalization_Rtt C
  haveI : IsLocalization.AtPrime (localizedCompletion C epsh) (RingHom.ker epsh) := isLocalization_powerSeriesLocalization (k := k) (RingHom.ker epsh)
  refine ⟨fun x hx => ?_⟩
  obtain ⟨⟨a, s⟩, hxe⟩ := IsLocalization.mk'_surjective C.epsKernel.primeCompl x
  simp only at hxe
  subst hxe
  have hs := IsLocalization.map_units (chartLocalizationAtCentre C) s
  have e : IsLocalization.mk' (chartLocalizationAtCentre C) a s * algebraMap C.R (chartLocalizationAtCentre C) s = algebraMap C.R (chartLocalizationAtCentre C) a :=
    IsLocalization.mk'_spec _ _ _
  have ha : IsUnit (chartLocalizationToLocalizedCompletion cmp epsh heps (algebraMap C.R (chartLocalizationAtCentre C) a)) := by
    rw [← e, map_mul]
    exact hx.mul (hs.map _)
  have ha' : IsUnit (algebraMap (ChartCompletion C) (localizedCompletion C epsh) (cmp a)) := by
    have : chartLocalizationToLocalizedCompletion cmp epsh heps (algebraMap C.R (chartLocalizationAtCentre C) a) = chartToLocalizedCompletion cmp epsh a := chartLocalizationToLocalizedCompletion_algebraMap cmp epsh heps a
    rwa [this] at ha
  rw [IsLocalization.AtPrime.isUnit_to_map_iff (localizedCompletion C epsh) (RingHom.ker epsh)] at ha'
  have haR : a ∉ C.epsKernel := by
    intro h
    apply ha'
    show epsh (cmp a) = 0
    rw [heps a]; exact h
  have hau : IsUnit (algebraMap C.R (chartLocalizationAtCentre C) a) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (chartLocalizationAtCentre C) C.epsKernel a).mpr haR
  rw [← e] at hau
  exact isUnit_of_mul_isUnit_left hau

theorem flat_chartLocalizationToLocalizedCompletion (hH : IsHenselizationAtOrigin C.κ C.R C.vars) (hc : IsCompletionMap C cmp) (heps : ∀ z, epsh (cmp z) = C.toAmbient z) :
    letI := (chartLocalizationToLocalizedCompletion cmp epsh heps).toAlgebra; Module.Flat (chartLocalizationAtCentre C) (localizedCompletion C epsh) := by
  letI := algebraChartLocalization C
  haveI : IsLocalization.AtPrime (chartLocalizationAtCentre C) C.epsKernel := isLocalization_Rtt C
  letI iRB : Algebra (chartLocalizationAtCentre C) (localizedCompletion C epsh) := (chartLocalizationToLocalizedCompletion cmp epsh heps).toAlgebra
  letI iRh : Algebra C.R (ChartCompletion C) := cmp.toAlgebra
  letI iR : Algebra C.R (localizedCompletion C epsh) := (chartToLocalizedCompletion cmp epsh).toAlgebra
  haveI : IsScalarTower C.R (chartLocalizationAtCentre C) (localizedCompletion C epsh) := IsScalarTower.of_algebraMap_eq fun z =>
    (chartLocalizationToLocalizedCompletion_algebraMap cmp epsh heps z).symm
  haveI : IsScalarTower C.R (ChartCompletion C) (localizedCompletion C epsh) := IsScalarTower.of_algebraMap_eq fun z => rfl
  haveI : Module.Flat C.R (ChartCompletion C) := flat_chartCompletionMap hH cmp hc
  haveI : IsLocalization.AtPrime (localizedCompletion C epsh) (RingHom.ker epsh) := isLocalization_powerSeriesLocalization (k := k) (RingHom.ker epsh)
  haveI : Module.Flat (ChartCompletion C) (localizedCompletion C epsh) := IsLocalization.flat (localizedCompletion C epsh) (RingHom.ker epsh).primeCompl
  haveI : Module.Flat C.R (localizedCompletion C epsh) := Module.Flat.trans C.R (ChartCompletion C) (localizedCompletion C epsh)
  exact (Module.flat_iff_of_isLocalization (chartLocalizationAtCentre C) C.epsKernel.primeCompl (localizedCompletion C epsh)).mpr inferInstance

end Foliation.AllRanks.Local.Slicing
