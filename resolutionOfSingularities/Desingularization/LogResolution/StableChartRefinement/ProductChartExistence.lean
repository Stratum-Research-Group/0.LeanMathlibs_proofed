import Desingularization.LogResolution.StableChartRefinement.SpecializationCharts
import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfVariables
import Desingularization.LogResolution.HahnFieldEmbeddings.RefinedSecondChart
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

theorem productChartExists : ProductChartExists (X := X) (Y := Y) := by
  intro Z hB hc hΩ hk A₂ hA₂ hC₂
  obtain ⟨C, A, h, -⟩ := AdditiveWords.existsRefinedSecondChart Z hB hc hΩ hk (isGaussTuple_variables Z) A₂ hA₂ hC₂ ∅
  exact ⟨C, A, h⟩

end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
