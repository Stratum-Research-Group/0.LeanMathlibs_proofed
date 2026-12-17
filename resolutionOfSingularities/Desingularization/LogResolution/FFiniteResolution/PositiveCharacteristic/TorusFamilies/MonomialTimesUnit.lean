import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RescaleCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_monomials_mul_unit_eq {π : IdealSheaf k K} {z ξ : Subalgebra k K} (hzξ : IsLocalizationOf z ξ)
    (hmono : ∀ n ∈ monomials π ξ, ∃ m ∈ monomials π z, IsUnitIn ξ (n / m)) {n : K} (hn : n ∈ monomials π ξ) :
    ∃ m u1 u2 : K, m ∈ monomials π z ∧ u1 ∈ z ∧ u2 ∈ z ∧ IsUnitIn ξ u1 ∧ IsUnitIn ξ u2 ∧ n * u2 = m * u1 := by
  obtain ⟨m, hm, hu⟩ := hmono n hn
  obtain ⟨u1, h1, u2, h2, hu2, he⟩ := hzξ.2 (n / m) hu.1
  have hm0 : m ≠ 0 := hm.2.1
  have hu20 : u2 ≠ 0 := hu2.2.1
  have hcross : n * u2 = u1 * m := (div_eq_div_iff hm0 hu20).1 he
  have hu1 : u1 = n / m * u2 := by
    rw [he]
    field_simp
  refine ⟨m, u1, u2, hm, h1, h2, ?_, hu2, ?_⟩
  · rw [hu1]
    exact isUnitIn_mul hu hu2
  · rw [hcross]
    ring

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients
