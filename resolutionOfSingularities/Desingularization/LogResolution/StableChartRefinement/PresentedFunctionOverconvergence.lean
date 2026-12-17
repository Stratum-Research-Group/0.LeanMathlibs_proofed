import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.DoubleCoeffBounds
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

theorem presentedFunctionOverconvergence : PresentedFunctionOverconvergence.{u} :=
  presentedFunctionOverconvergence_of_descendsToCharts fun K _ v γ hγ _ F _ _ _ _ e f hf => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence.hasOverconvergenceRescaling K v γ hγ F e f hf

end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
