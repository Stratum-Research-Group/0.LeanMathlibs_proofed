import Desingularization.LogResolution.FunctionFieldModels.AffineOpenCharts
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
import Desingularization.LogResolution.FunctionFieldModels.StalkImages
import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
namespace StalksInFunctionField
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.LogResolution.SchemeModels.FunctionFieldModel S k K)

theorem coe_stalkEquivStalkImage (x : S) (a : S.presheaf.stalk x) : (Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkEquivStalkImage M x a : K) = Desingularization.LogResolution.SchemeModels.VarietyCharts.stalkToField M x a := rfl

end StalksInFunctionField
end Desingularization.LogResolution.SchemeModels
