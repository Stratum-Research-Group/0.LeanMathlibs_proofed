import Desingularization.WeakFactorization.ToricDomination.DominatedCharts
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

theorem dominated_models_toroidal_of_chart_condition (k : Type u) [Field k] [PerfectField k] (hCh : GoodChartOfIsChartAt k) :
    CanonicalToroidal k := by
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  intro K L _ _ _ _ S X D hOK hWD hXv _ hOver _ hH R hR
  exact exists_dominated_toric_chart
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
    hCh S X D hOK hWD hXv hOver hH R hR

theorem dominated_models_toroidal (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.CanonicalToroidal k := by
  exact dominated_models_toroidal_of_chart_condition k
    (Desingularization.WeakFactorization.WallCharts.ToricLogCharts.toric_chart_of_isChartAt k)

end Desingularization.WeakFactorization.ToricDomination
