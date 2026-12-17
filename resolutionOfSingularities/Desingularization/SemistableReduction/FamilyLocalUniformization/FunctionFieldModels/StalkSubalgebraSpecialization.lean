import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
namespace StalkSpecialization
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

theorem coe_stalkEquivStalkSubalgebra (x : S) (a : S.presheaf.stalk x) : (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkEquivStalkSubalgebra M x a : K) = Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M x a := rfl

end StalkSpecialization
end Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels
