import Desingularization.SemistableReduction.StableCharts.StableToricRefinementOfStabilityCriteria
import Desingularization.SemistableReduction.StableCharts.StabilityCriteria
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem existsStableToricRefinement_of_ballBound_families_tori (hStableToricRefinementOfBallBound : ExistsStableToricRefinementOfBallBound k Ω (normValuation Ω)) (hBallNormTransferFamilies : BallNormTransferFamilies (X := X) (Y := Y)) (hBT : BallNormTransferTori (X := X) (Y := Y)) :
    TowerExtensions.ExistsStableToricRefinement (X := X) (Y := Y) := by
  intro Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk
  have := hC
  have := hA
  have := hk
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    change ‖algebraMap k Ω c‖₊ = 1
    exact NNReal.eq (by simpa using hB.triv c hc)
  exact existsStableToricRefinement_of_stabilityCriteriaHold hStableToricRefinementOfBallBound (stabilityCriteriaHold_of_valuation_algebraMap_eq_one hw) (existsProductChart hw)
    (chartHenselizationClosed_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw))
    hBallNormTransferFamilies hBT Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk

end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
