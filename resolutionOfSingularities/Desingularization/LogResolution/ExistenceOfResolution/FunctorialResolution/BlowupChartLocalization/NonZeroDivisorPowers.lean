import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.ChartRingMaps
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.NonZeroDivisorPowers
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.unit_mul_mem_nonZeroDivisors {L : Type u} [CommRing L] {u x : L} (hu : IsUnit u) (hx : x ∈ nonZeroDivisors L) :
    u * x ∈ nonZeroDivisors L := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  have hzu : z * u = 0 := mem_nonZeroDivisors_iff_right.mp hx _ (by rw [mul_assoc]; exact hz)
  exact hu.mul_left_eq_zero.1 hzu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.cancel_nonZeroDivisor_pow {L : Type u} [CommRing L] {x y z : L} (hz : z ∈ nonZeroDivisors L) (n : ℕ)
    (h : x * z ^ n = y * z ^ n) : x = y :=
  sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.mp (pow_mem hz n) (x - y) (by rw [sub_mul, h, sub_self]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.algebraMap_atPrime_mem_nonZeroDivisors {R H : Type u} [CommRing R] [CommRing H] (a : R) (φ : R →+* H) (Q : Ideal H)
    [Q.IsPrime] (hα : φ a ∈ nonZeroDivisors H) :
    algebraMap H (Localization.AtPrime Q) (φ a) ∈ nonZeroDivisors (Localization.AtPrime Q) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  obtain ⟨⟨h, m⟩, hzm⟩ := IsLocalization.surj Q.primeCompl z
  have h1 : algebraMap H (Localization.AtPrime Q) (h * φ a) = 0 := by
    rw [map_mul, ← hzm, mul_right_comm, hz, zero_mul]
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).1 h1
  have h2 : (c : H) * h = 0 :=
    mem_nonZeroDivisors_iff_right.mp hα _ (by rw [mul_assoc]; exact hc)
  have h3 : algebraMap H (Localization.AtPrime Q) h = 0 :=
    (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).2 ⟨c, h2⟩
  rw [h3] at hzm
  exact (IsLocalization.map_units (Localization.AtPrime Q) m).mul_left_eq_zero.1 hzm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.NonZeroDivisorPowers
