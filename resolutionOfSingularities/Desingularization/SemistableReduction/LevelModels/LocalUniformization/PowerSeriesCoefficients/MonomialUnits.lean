import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RenamedCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K')

theorem map_inv_of_isUnitIn {x : K} (hx : IsUnitIn ξ x) : ρ ⟨x⁻¹, hx.2.2⟩ = (ρ ⟨x, hx.1⟩)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, show (⟨x⁻¹, hx.2.2⟩ * ⟨x, hx.1⟩ : ξ) = 1 from Subtype.ext (inv_mul_cancel₀ hx.2.1), map_one]

theorem isUnitIn_of_residueImage_le {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hle : residueImage ρ R ≤ R') {y : K'} (hy : IsUnitIn (residueImage ρ R) y) :
    IsUnitIn R' y := ⟨hle hy.1, hy.2.1, hle hy.2.2⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousIndependence
