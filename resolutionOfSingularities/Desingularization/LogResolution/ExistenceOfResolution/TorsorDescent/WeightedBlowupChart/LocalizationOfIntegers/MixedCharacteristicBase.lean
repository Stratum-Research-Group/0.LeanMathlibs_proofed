import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.MixedCharacteristicBase
open scoped BigOperators
section
universe u

section
variable {k : Type u} [CommRing k] {p : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.zero_not_mem_submonoid (M : Submonoid ℤ) [IsLocalization M k] (hp : ¬ IsUnit (p : k)) : (0 : ℤ) ∉ M := by
  intro h0
  apply hp
  have hsub : Subsingleton k := IsLocalization.subsingleton (M := M) h0
  exact isUnit_of_subsingleton _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.le_nonZeroDivisors (M : Submonoid ℤ) [IsLocalization M k] (hp : ¬ IsUnit (p : k)) : M ≤ nonZeroDivisors ℤ :=
  le_nonZeroDivisors_of_noZeroDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.zero_not_mem_submonoid (k := k) M hp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.prime_dvd_pow_sub_self (hpp : p.Prime) (a : ℤ) : (p : ℤ) ∣ a ^ p - a := by
  have := Fact.mk hpp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.isMaximalSpanNatCast_of_isLocalization (M : Submonoid ℤ) [IsLocalization M k] (hpp : p.Prime) (hp : ¬ IsUnit (p : k)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    apply hp
    rw [Ideal.mem_span_singleton] at h1
    exact isUnit_of_dvd_one h1
  · intro J x hJ hx hxJ
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    dsimp only at hx hxJ ⊢
    have hpa : ¬ (p : ℤ) ∣ a := by
      rintro ⟨c, rfl⟩
      apply hx
      rw [Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' k c s, ?_⟩
      rw [IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_eq_mul_mk'_one c, map_mul]
      simp only [map_natCast]
      ring
    have hcop : IsCoprime (p : ℤ) a :=
      (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hpp).irreducible).mpr hpa
    obtain ⟨u, w, huw⟩ := hcop
    have hpJ : (p : k) ∈ J := hJ (Ideal.mem_span_singleton_self _)
    have heq : algebraMap ℤ k u * (p : k) + algebraMap ℤ k (w * s) * IsLocalization.mk' k a s = 1 := by
      rw [map_mul, mul_assoc, IsLocalization.mk'_spec', ← map_natCast (algebraMap ℤ k), ← map_mul, ← map_mul,
        ← map_add, huw, map_one]
    rw [← heq]
    exact J.add_mem (J.mul_mem_left _ hpJ) (J.mul_mem_left _ hxJ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.perfectResidueFields_of_isLocalization (M : Submonoid ℤ) [IsLocalization M k] (hpp : p.Prime) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PerfectResidueFields k p := by
  intro m _ hpm a
  refine ⟨a, ?_⟩
  have hle : Ideal.span {(p : k)} ≤ m := by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hpm
  apply hle
  rw [Ideal.mem_span_singleton]
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective M a
  dsimp only
  set σ := algebraMap ℤ k (s : ℤ) with hσ
  have hu : IsUnit (σ ^ (p + 1)) := (IsLocalization.map_units k s).pow _
  rw [← hu.dvd_mul_left]
  have hkey : σ ^ (p + 1) * (IsLocalization.mk' k c s ^ p - IsLocalization.mk' k c s) =
      algebraMap ℤ k ((s : ℤ) * (c ^ p - c) - c * ((s : ℤ) ^ p - s)) := by
    have hs : IsLocalization.mk' k c s * σ = algebraMap ℤ k c := IsLocalization.mk'_spec k c s
    have e1 : σ ^ (p + 1) * IsLocalization.mk' k c s ^ p = σ * (IsLocalization.mk' k c s * σ) ^ p := by ring
    have e2 : σ ^ (p + 1) * IsLocalization.mk' k c s = σ ^ p * (IsLocalization.mk' k c s * σ) := by ring
    rw [mul_sub, e1, e2, hs]
    simp only [map_sub, map_mul, map_pow, hσ]
    ring
  rw [hkey, ← map_natCast (algebraMap ℤ k)]
  apply map_dvd
  exact dvd_sub (dvd_mul_of_dvd_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.prime_dvd_pow_sub_self hpp c) _) (dvd_mul_of_dvd_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.prime_dvd_pow_sub_self hpp s) _)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.isMixedCharBase_of_isLocalization_int {k : Type u} [CommRing k] {p : ℕ} (hloc : ∃ M : Submonoid ℤ, IsLocalization M k)
    (hpp : p.Prime) (hp : ¬ IsUnit (p : k)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsMixedCharBase k p := by
  obtain ⟨M, hM⟩ := hloc
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.le_nonZeroDivisors M hp
  refine ⟨⟨IsLocalization.isDomain_of_le_nonZeroDivisors (M := M) (S := k) hle,
    IsLocalization.isNoetherianRing M k inferInstance,
    charZero_of_injective_algebraMap (IsLocalization.injective k hle)⟩, hpp, hp,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.isMaximalSpanNatCast_of_isLocalization M hpp hp, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.perfectResidueFields_of_isLocalization M hpp⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LocalizationOfIntegers.MixedCharacteristicBase
