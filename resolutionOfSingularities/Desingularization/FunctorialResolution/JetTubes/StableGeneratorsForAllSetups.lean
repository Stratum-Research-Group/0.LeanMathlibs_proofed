import Desingularization.FunctorialResolution.JetTubes.StabilityForAllSetups
import Desingularization.FunctorialResolution.JetTubes.JetSetup.StableJacobianGeneratorsOfTubes
import Desingularization.FunctorialResolution.JetTubes.JetSetup.StableNormalGeneratorsOfTubes
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CloseGroupoidPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.GroupoidTransitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.GradingTwist.GradingTwist
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals.ChartFittingIdeals
import Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup

noncomputable section

theorem stable_j_generators_all (hE' : UniqueNearestFamilyArc.{u}) : JetStabilityForAllSetups.{u} := by
  intro k _ A K _ _ _ _ Q q m _ S a hchart hρ
  have : Desingularization.PerfectBaseField k := ⟨S.perfectField⟩
  have hbase := JetSetup.initialAlgebra_invariant S hρ
  have hcharts : S.SmoothChartsExist :=
    JetSetup.smoothChartsExist_of_parameter S (JetSetup.exists_smooth_chart_at_parameter S)
  have hcenter : S.CenterIdealCoactionStable hρ :=
    JetSetup.centerIdeal_coaction_stable hρ
      (JetSetup.centerVanishing_coaction_invariant hρ hcharts
        (JetSetup.fiberCondition_frame_invariant S) (JetSetup.point_lifting S) hbase) hbase
  have htransport : S.NearbyFormalPointsTransport :=
    JetSetup.groupoid_transition_exists S (JetSetup.exists_close_groupoid_point S)
      GradingTwist.fittingValueAtArc_twist_eq hE' fittingValueAtArc_eq_of_jetBasisChange hchart a
  exact JetSetup.stable_j_generators_of_tube S hρ integral_closure_ideal_smooth_base_change hcenter hcharts htransport a

theorem stable_n_generators_all (hE' : UniqueNearestFamilyArc.{u}) : NormalizationStabilityForAllSetups.{u} := by
  intro k _ A K _ _ _ _ Q q m _ S a hchart hρ
  have : Desingularization.PerfectBaseField k := ⟨S.perfectField⟩
  have hbase := JetSetup.initialAlgebra_invariant S hρ
  have hcharts : S.SmoothChartsExist :=
    JetSetup.smoothChartsExist_of_parameter S (JetSetup.exists_smooth_chart_at_parameter S)
  have hcenter : S.CenterIdealCoactionStable hρ :=
    JetSetup.centerIdeal_coaction_stable hρ
      (JetSetup.centerVanishing_coaction_invariant hρ hcharts
        (JetSetup.fiberCondition_frame_invariant S) (JetSetup.point_lifting S) hbase) hbase
  have htransport : S.NearbyFormalPointsTransport :=
    JetSetup.groupoid_transition_exists S (JetSetup.exists_close_groupoid_point S)
      GradingTwist.fittingValueAtArc_twist_eq hE' fittingValueAtArc_eq_of_jetBasisChange hchart a
  exact JetSetup.stable_n_generators_of_tube S hρ integral_closure_ideal_smooth_base_change hcenter hcharts htransport a

end

end Desingularization.FunctorialResolution.JetTubes
