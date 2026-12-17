import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionPreserved
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildOffZeroClause
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildDivisorData
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildInclusion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildEarlierGeneratorsCase
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChildInvariant
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.nodeInvariant_child : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariantStep.{u} := by
  intro k _ A _ _ _ r hkA Sj IW pw _ CI Dom cidx Dset N D hmono hDom hD hN F hF l hl
  have hDomN := hN.1
  have hC := hN.2.1
  have hI := hN.2.2.1
  have hFK := hN.2.2.2.1
  have hz := hN.2.2.2.2.1
  have hπ := hN.2.2.2.2.2.1
  have hoth := hN.2.2.2.2.2.2.2.2.1
  have hnear := hN.2.2.2.2.2.2.2.2.2
  have hDom' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.domainCondition_child hDom hI hDomN hF hl
  have hP := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.pi_condition_child hD hI hC hπ hF hl
  exact ⟨hDom', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.degreeZeroPart_child_eq _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant hkA hD hI hFK hC hF hl, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.iteratedInversionInvariant_child _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant hD hI hF hl,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.hasFullConstantField_child hFK F l, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.divisor_eq_zero_child hz F l (hF.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl)).1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.exists_pi_child hD hI hC hπ hF hl,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.conditions_child_awayFromPi _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant hkA hD hN hF hl hmono hDom' hP, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.conditions_child_nearPi _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant hkA hD hN hF hl hP,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.colIdeal_other_child F l hmono hDomN hDom' hoth, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.colIdeal_near_child F l hmono hDomN hDom' hnear⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChildInvariant
