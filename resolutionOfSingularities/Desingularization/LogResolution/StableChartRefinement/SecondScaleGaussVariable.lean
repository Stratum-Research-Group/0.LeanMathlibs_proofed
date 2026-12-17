import Desingularization.LogResolution.StableChartRefinement.SpecializationCharts
import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfVariables
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem adjoinTuple_variables (Z : GaussExtension Y) : adjoinTuple K (allGaussVars Z) = adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  classical
  rw [adjoinTuple_adjoinTuple_eq_sup_adjoin_variables, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem normValuation_secondScale_div_gaussVariable_le_one (Y : PushedValuationWithFamilies X) : normValuation Ω (((X.ν₂ : K) : Ω) / Y.u) ≤ 1 := by
  rw [map_div₀, normValuation_gaussVariable]
  have h1 := X.ν_le.1
  have h2 := Y.ru_gt
  have hru := Y.ru_pos
  have hw : normValuation Ω ((X.ν₂ : K) : Ω) = ‖((X.ν₂ : K) : Ω)‖₊ := rfl
  rw [hw, div_le_one hru]
  exact (lt_of_mul_lt_mul_left (h1.trans_lt h2) bot_le).le

end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
