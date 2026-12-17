import Desingularization.LogResolution.StableChartRefinement.StableToricRefinementOfProductChart
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.GaussTuplePermutation
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ValuationCharts.NewtonIteration
import Desingularization.LogResolution.ValuationCharts.LocalUniformizationDescent
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace StableToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem stableToricRefinementExists_of_preservesBallNorms (hStableToricRefinementOfBallBound : ExistsStableRefinementOfFull k Ω (normValuation Ω)) (hBallNormTransferFamilies : PreservesBallNormsFamilies (X := X) (Y := Y)) (hBT : PreservesBallNormsTori (X := X) (Y := Y)) :
    ChartDynamics.StableToricRefinementExists (X := X) (Y := Y) := by
  intro Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := by
    intro c hc
    change ‖algebraMap k Ω c‖₊ = 1
    exact NNReal.eq (by simpa using hB.triv c hc)
  exact stableToricRefinementExists_of_existsProductChart hStableToricRefinementOfBallBound (stabilityProperties hw) (existsProductChart hw)
    (chartHenselizationClosed_of_chartIsIntegrallyClosed hw (LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw))
    hBallNormTransferFamilies hBT Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk

end StableToricRefinement

end Desingularization.LogResolution.PushedBall
