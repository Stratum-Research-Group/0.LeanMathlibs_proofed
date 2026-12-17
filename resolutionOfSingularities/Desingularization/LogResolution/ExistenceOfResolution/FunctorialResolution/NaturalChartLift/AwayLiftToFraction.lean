import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.CommonDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.AwayLiftToFraction
section

universe u

section
variable {Q : Type u} [CommRing Q] (a : Q) [IsDomain (Localization.Away a)] (c z : Q)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isUnit_algebraMap_left_factor (hc : c = a * z) : IsUnit (algebraMap Q (Localization.Away c) a) := by
  have : IsUnit (algebraMap Q (Localization.Away c) c) := IsLocalization.Away.algebraMap_isUnit c
  rw [show algebraMap Q (Localization.Away c) c = algebraMap Q (Localization.Away c) a * algebraMap Q (Localization.Away c) z
    by rw [← map_mul, ← hc]] at this
  exact isUnit_of_mul_isUnit_left this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isUnit_algebraMap_right_factor (hc : c = a * z) : IsUnit (algebraMap Q (Localization.Away c) z) := by
  have : IsUnit (algebraMap Q (Localization.Away c) c) := IsLocalization.Away.algebraMap_isUnit c
  rw [show algebraMap Q (Localization.Away c) c = algebraMap Q (Localization.Away c) a * algebraMap Q (Localization.Away c) z
    by rw [← map_mul, ← hc]] at this
  exact isUnit_of_mul_isUnit_right this

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd (hc : c = a * z) : Localization.Away a →+* Localization.Away c :=
  IsLocalization.Away.lift a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isUnit_algebraMap_left_factor a c z hc)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd_algebraMap (hc : c = a * z) (q : Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd a c z hc (algebraMap Q _ q) = algebraMap Q _ q := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd, IsLocalization.Away.lift_eq]

variable (hc : c = a * z) (h : Localization.Away a) (m : ℕ) (hh : h * algebraMap Q _ a ^ m = algebraMap Q _ z) (h0 : h ≠ 0)
include hc hh h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isUnit_algebraMap_fraction : IsUnit ((algebraMap (Localization.Away a) (FractionRing (Localization.Away a))).comp
    (algebraMap Q (Localization.Away a)) c) := by
  rw [isUnit_iff_ne_zero, RingHom.comp_apply, ne_eq,
    IsFractionRing.to_map_eq_zero_iff (R := Localization.Away a) (K := FractionRing (Localization.Away a)),
    show algebraMap Q (Localization.Away a) c = algebraMap Q _ a * algebraMap Q _ z by rw [← map_mul, ← hc], ← hh]
  have ha : IsUnit (algebraMap Q (Localization.Away a) a) := IsLocalization.Away.algebraMap_isUnit a
  exact mul_ne_zero ha.ne_zero (mul_ne_zero h0 (pow_ne_zero _ ha.ne_zero))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction : Localization.Away c →+* FractionRing (Localization.Away a) :=
  IsLocalization.Away.lift c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isUnit_algebraMap_fraction a c z hc h m hh h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction_algebraMap (q : Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction a c z hc h m hh h0 (algebraMap Q _ q) =
    algebraMap (Localization.Away a) (FractionRing (Localization.Away a)) (algebraMap Q _ q) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction, IsLocalization.Away.lift_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction_comp_awayLiftOfDvd (o : Localization.Away a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction a c z hc h m hh h0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd a c z hc o) =
    algebraMap (Localization.Away a) (FractionRing (Localization.Away a)) o := by
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction a c z hc h m hh h0).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd a c z hc) =
      algebraMap (Localization.Away a) (FractionRing (Localization.Away a)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext q
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction_algebraMap]
  exact RingHom.congr_fun this o

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction_injective : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction a c z hc h m hh h0) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨k, q, hq⟩ := IsLocalization.Away.surj c w
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction a c z hc h m hh h0 (algebraMap Q _ q) = 0 := by rw [← hq, map_mul, hw, zero_mul]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction_algebraMap, IsFractionRing.to_map_eq_zero_iff, IsLocalization.map_eq_zero_iff (Submonoid.powers a)] at h1
  obtain ⟨⟨_, r, rfl⟩, hr⟩ := h1
  have h2 : algebraMap Q (Localization.Away c) q = 0 := by
    have h3 := congrArg (algebraMap Q (Localization.Away c)) hr
    rw [map_mul, map_zero, map_pow] at h3
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isUnit_algebraMap_left_factor a c z hc).pow r).mul_right_eq_zero.mp h3
  rw [h2] at hq
  exact ((IsLocalization.Away.algebraMap_isUnit c).pow k).mul_left_eq_zero.mp hq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.algebraMap_mem_range_awayLiftToFraction (o : Localization.Away a) :
    algebraMap (Localization.Away a) (FractionRing (Localization.Away a)) o ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction a c z hc h m hh h0).range :=
  ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction_comp_awayLiftOfDvd a c z hc h m hh h0 o⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.inv_mem_range_awayLiftToFraction :
    (algebraMap (Localization.Away a) (FractionRing (Localization.Away a)) h)⁻¹ ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction a c z hc h m hh h0).range := by
  have hu : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd a c z hc h) := by
    have h1 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd a c z hc) hh
    rw [map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd_algebraMap] at h1
    exact isUnit_of_mul_isUnit_left (h1 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isUnit_algebraMap_right_factor a c z hc)
  refine ⟨(hu.unit⁻¹ : (Localization.Away c)ˣ), ?_⟩
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction a c z hc h m hh h0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd a c z hc h) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction a c z hc h m hh h0 (hu.unit⁻¹ : (Localization.Away c)ˣ) = 1 := by
    rw [← map_mul]; simp
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction_comp_awayLiftOfDvd] at h2
  exact (eq_inv_of_mul_eq_one_right h2)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.AwayLiftToFraction
