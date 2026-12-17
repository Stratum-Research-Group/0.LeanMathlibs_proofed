import Desingularization.WeakFactorization.BirationalCobordism.BirationalLinksFromEnds
import Desingularization.WeakFactorization.BirationalCobordism.EndsFromChartProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations

universe u

theorem exists_birationalLinks (k : Type u) [Field k] : LinksBetweenChambers k := by
  refine exists_birationalLinks_of_ends k ?_
  intro _ K L _ _ _ _ F Y I a₀ b₀ J0 Jinf D
  have hE : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D := exceptional_principal k F Y I a₀ b₀ J0 Jinf D
  have hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D := degree_locus_charts k F Y I a₀ b₀ J0 Jinf D
  have hC : SlicesCoveredByCharts k F Y I a₀ b₀ J0 Jinf D := by
    apply InvariantCharts.slicesCoveredByCharts_of_basicOpenChart <;> assumption
  have hQ : QuotientsAreCharts k F Y I a₀ b₀ J0 Jinf D := by
    apply InvariantCharts.quotient_charts; assumption
  have hI : QuotientIndependentOfDegree k F Y I a₀ b₀ J0 Jinf D := by
    apply InvariantCharts.quotientIndependentOfDegree_of_basicOpenChart; assumption
  exact endsOfCobordism_of_chart_properties k F Y I a₀ b₀ J0 Jinf D hE hD hC hQ hI

end Desingularization.WeakFactorization.BirationalCobordism
