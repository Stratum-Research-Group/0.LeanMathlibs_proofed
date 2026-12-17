import Desingularization.SemistableReduction.SeriesFamilies.CoefficientRescaling
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.PairScaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mul_unit_eq_monomial_mul_unit {π : Desingularization.LogRegularModels.IdealSheaf k K} {z ξ : Subalgebra k K} (hzξ : IsLocalizationOf z ξ)
    (hmono : ∀ n ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ m ∈ Desingularization.LogRegularModels.monomials π z, Desingularization.LogRegularModels.IsUnitIn ξ (n / m)) {n : K} (hn : n ∈ Desingularization.LogRegularModels.monomials π ξ) :
    ∃ m u1 u2 : K, m ∈ Desingularization.LogRegularModels.monomials π z ∧ u1 ∈ z ∧ u2 ∈ z ∧ Desingularization.LogRegularModels.IsUnitIn ξ u1 ∧ Desingularization.LogRegularModels.IsUnitIn ξ u2 ∧ n * u2 = m * u1 := by
  obtain ⟨m, hm, hu⟩ := hmono n hn
  obtain ⟨u1, h1, u2, h2, hu2, he⟩ := hzξ.2 (n / m) hu.1
  have hm0 : m ≠ 0 := hm.2.1
  have hu20 : u2 ≠ 0 := hu2.2.1
  have he' : n * u2 = u1 * m := (div_eq_div_iff hm0 hu20).1 he
  have hu1 : u1 = n / m * u2 := by
    rw [he]
    field_simp
  refine ⟨m, u1, u2, hm, h1, h2, ?_, hu2, ?_⟩
  · rw [hu1]
    exact isUnitIn_mul hu hu2
  · rw [he']
    ring

end Desingularization.SemistableReduction.BallFamilies.PairScaling
