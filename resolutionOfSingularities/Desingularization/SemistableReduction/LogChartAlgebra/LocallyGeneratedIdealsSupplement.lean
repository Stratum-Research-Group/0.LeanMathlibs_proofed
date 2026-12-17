import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.SemistableReduction.Patching.MonomialSubmodule
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
import Desingularization.Statements

open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_mono {R : Subalgebra k K} {A B : Set K} (h : A ⊆ B) : _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B :=
  Submodule.span_mono h

end Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves

