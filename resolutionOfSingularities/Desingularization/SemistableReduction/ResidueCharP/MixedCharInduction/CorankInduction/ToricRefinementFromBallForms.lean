import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableToricRefinement
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementOfGaussHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.AutomorphismBallForms
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementOfGenericBallForms
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementFromStability
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallDynamics.ExistsStableToricRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallDynamics.ExistsStableToricRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding FamilyPreservesBallNorms MonomialBoundsOfTorusAutomorphisms existsStableToricRefinement_of_ballNorms_of_productChart existsStableToricRefinement_of_familyPreservesBallNorms
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem existsToricRefinementStable_of_ballForms (hToricRefinementEventuallyStable : ExistsToricRefinementEventuallyStable k Ω (normValuation Ω)) (hFamilyAutomorphismBallForm : FamilyAutomorphismBallForm (X := X) (Y := Y)) (hBT : TorusAutomorphismBallForm (X := X) (Y := Y)) :
    BackwardStability.ExistsToricRefinementStable (X := X) (Y := Y) := by
  intro Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk
  have := hC
  have := hA
  have := hk
  have hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground
  exact existsToricRefinementStable_of_ballForms_of_stability hToricRefinementEventuallyStable (stabilityProperties_of_isGround hw) (existsProductChart hw)
    (chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (ValuationCharts.GroundFields.chartRingsNormal hw))
    hFamilyAutomorphismBallForm hBT Z D h1 h2 h3 h4 h5 h6 h7 h8 hsm hti hB hC hA hk

end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
