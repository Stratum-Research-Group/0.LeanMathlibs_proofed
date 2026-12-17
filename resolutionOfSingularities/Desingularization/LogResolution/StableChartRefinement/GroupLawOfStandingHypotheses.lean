import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GroupLawOfParameterFixing
import Desingularization.LogResolution.StableChartRefinement.CloseMovesAndJacobianBound
import Desingularization.LogResolution.StableChartRefinement.FamilyParamsGaussTuple
import Desingularization.LogResolution.StableChartRefinement.HenselianRestrictedPowerSeries
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.ValuationCharts.TrivialValuationDerivations
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ValuationCharts.NewtonIteration
import Desingularization.LogResolution.ValuationCharts.LocalUniformizationDescent
import Desingularization.LogResolution.StableChartRefinement.LocalMonomialization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedFamilies

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem hasGroupLaw_of_standingHypotheses (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) (hE₁ : HasLocalMonomialization Y.pushedGround (normValuation _) Y.Q.fieldRange) :
    ∀ t Φ₁, FixesParameterAndMatchesPoints Y t Φ₁ → Φ₁.HasGroupLaw :=
  hasGroupLaw_of_fixesParameterAndMatchesPoints PushedValuation.pushedJacobianBound PushedBall.pushedBallLemmaOfMem Y H hE₁

end
end PushedFamilies
end Desingularization.LogResolution.PushedBall
