import Desingularization.WeakFactorization.ChamberCharts.OverPoint.WallExponentsAtPoints
import Desingularization.WeakFactorization.ChamberCharts.OverPoint.SncOfDegreeOneUnits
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
namespace Desingularization.WeakFactorization.ChamberCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

theorem chamberCharts_exist' : Desingularization.WeakFactorization.ChamberChartExists.{u} := by
  intro k K L _ _ _ _ _ _ F Y I Wd C hadj R1 hR1 R0 hR0 hd Ch hCh
  haveI : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  obtain ⟨o⟩ := nonempty_wallChamberPoint (Wd := Wd) hR1 hR0
  refine ⟨o.invertedIndices Ch, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    unfold OverPoint.invertedIndices at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hj.1
  · exact o.base_mem_spec_coneAlgebra hadj hd hCh
  · intro l
    exact o.degreeIdeal_eq_span hadj hd hCh l
  · exact o.radical_divisorIdeal_eq hadj hd hCh
  · intro s hs
    exact ⟨o.exists_wall_exponent hadj hd hCh s hs, o.exists_index_on_side hadj hd hCh s hs⟩
  · intro h1
    exact o.exists_unit_weight_one hadj hd hCh h1
  · intro hf
    exact o.snc_of_unit_of_degree_one hadj hd hCh hf

end Desingularization.WeakFactorization.ChamberCharts
