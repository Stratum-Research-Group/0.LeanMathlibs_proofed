import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableToricRefinementOfProductChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityOfGroundFields
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalIdempotent
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem existsStableToricRefinement_of_familyPreservesBallNorms (hToricRefinementEventuallyStable : ExistsToricRefinementEventuallyStable k Ω (normValuation Ω)) (hFamilyPreservesBallNorms : FamilyPreservesBallNorms (X := X) (Y := Y)) (hBT : MonomialBoundsOfTorusAutomorphisms (X := X) (Y := Y)) :
    BallDynamics.ExistsStableToricRefinement (X := X) (Y := Y) := by
  intro Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk
  have := hC
  have := hA
  have := hk
  have hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground
  exact existsStableToricRefinement_of_ballNorms_of_productChart hToricRefinementEventuallyStable (stabilityProperties_of_isGround hw) (existsProductChart hw)
    (chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (ValuationCharts.GroundFields.chartRingsNormal hw))
    hFamilyPreservesBallNorms hBT Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk

end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
