import Foliation.AllRanks.Local.LieAlgebroid.CyclicBlockReduction
import Foliation.AllRanks.Local.LieAlgebroid.CyclicBlockCompletionExists
import Foliation.AllRanks.Local.LieAlgebroid.CentredUnitCharts
import Foliation.AllRanks.Local.LieAlgebroid.UnitChartOfCyclicBlocks
import Foliation.AllRanks.Local.Splitting.DescentToBaseField
import Foliation.AllRanks.Local.Assembly.LocalUniformizationFromDichotomy

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

theorem dichotomy_of_liftedChart (hP0 : ExistsUnitChartOfImageNotContinuous.{u}) (hL4 : ResidueConnectionsFlat.{u}) (hL5 : ResidueDataSymmetries.{u}) (hC : ExistsUnitChartOfSlopeInequalities.{u}) :
    ResolvedUnlessTerminal.{u} :=
  Assembly.localUniformization_nonterminal_of_inputs hP0 hL4 lieAlgebroidFrameDecomposition derivationOrder_and_boundaryBracket hL5 (fun _ _ _ _ _ _ K F => Splitting.exists_rational_degreeZero_phiLtTau K F)
    (existsUnitChartOfPhiLtTau_of_slopeInequalities hL4 hC)

theorem continuousCase_of_chartAfterReparam (h4 : ResidueConnectionsFlat.{u}) (h9 : ExistsUnitChartOfCyclicBlockCompletion.{u}) : ExistsUnitChartOfPhiLtTau.{u} :=
  existsUnitChartOfPhiLtTau_of_slopeInequalities h4 (existsUnitChartOfSlopeInequalities_of_cyclicBlocks existsCyclicBlockCompletion h9)

theorem dichotomy_of_chartAfterReparam (hP0 : ExistsUnitChartOfImageNotContinuous.{u}) (hL4 : ResidueConnectionsFlat.{u}) (hL5 : ResidueDataSymmetries.{u}) (h9 : ExistsUnitChartOfCyclicBlockCompletion.{u}) :
    ResolvedUnlessTerminal.{u} :=
  dichotomy_of_liftedChart hP0 hL4 hL5 (existsUnitChartOfSlopeInequalities_of_cyclicBlocks existsCyclicBlockCompletion h9)

theorem continuousCase_of_towerChartCore (h4 : ResidueConnectionsFlat.{u}) (h9a : ExistsThickTowerWithUnitCharts.{u}) : ExistsUnitChartOfPhiLtTau.{u} :=
  continuousCase_of_chartAfterReparam h4 (existsUnitChartOfCyclicBlockCompletion_of_centredCharts (existsThickTowerWithCentredUnitCharts_of_uncentred h9a))

theorem dichotomy_of_towerChartCore (hP0 : ExistsUnitChartOfImageNotContinuous.{u}) (hL4 : ResidueConnectionsFlat.{u}) (hL5 : ResidueDataSymmetries.{u}) (h9a : ExistsThickTowerWithUnitCharts.{u}) :
    ResolvedUnlessTerminal.{u} :=
  dichotomy_of_chartAfterReparam hP0 hL4 hL5 (existsUnitChartOfCyclicBlockCompletion_of_centredCharts (existsThickTowerWithCentredUnitCharts_of_uncentred h9a))

end Foliation.AllRanks.Local.LieAlgebroid
