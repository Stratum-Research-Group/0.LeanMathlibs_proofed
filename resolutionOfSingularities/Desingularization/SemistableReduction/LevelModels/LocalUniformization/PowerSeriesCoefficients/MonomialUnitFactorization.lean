import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientRescaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogenizationCoeffs
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem exists_mul_unit_eq_monomial_mul_unit {π : IdealSheaf vk K} {z ξ : Subalgebra vk.integer K} (hzξ : IsLocalizationOf z ξ)
    (hmono : ∀ n ∈ monomials π ξ, ∃ m ∈ monomials π z, IsUnitIn ξ (n / m)) {n : K} (hn : n ∈ monomials π ξ) :
    ∃ m u1 u2 : K, m ∈ monomials π z ∧ u1 ∈ z ∧ u2 ∈ z ∧ IsUnitIn ξ u1 ∧ IsUnitIn ξ u2 ∧ n * u2 = m * u1 := by
  obtain ⟨m, hm, hu⟩ := hmono n hn
  obtain ⟨u1, h1, u2, h2, hu2, he⟩ := hzξ.2 (n / m) hu.1
  have hm0 : m ≠ 0 := hm.2.1
  have hu20 : u2 ≠ 0 := hu2.2.1
  have he' : n * u2 = u1 * m := (div_eq_div_iff hm0 hu20).1 he
  have hu1 : u1 = n / m * u2 := by rw [he]; field_simp
  refine ⟨m, u1, u2, hm, h1, h2, ?_, hu2, by rw [he']; ring⟩
  rw [hu1]
  exact isUnitIn_mul hu hu2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogenizationCoeffs
