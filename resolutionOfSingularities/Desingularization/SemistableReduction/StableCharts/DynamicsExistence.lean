import Desingularization.SemistableReduction.StableCharts.Dynamics
import Desingularization.SemistableReduction.StableCharts.TowerExtensionCompatibility
import Desingularization.SemistableReduction.StableCharts.GaussBaseField
import Desingularization.SemistableReduction.StableCharts.GenericShiftOnBalls
import Desingularization.SemistableReduction.PushedTowers.GenericThirdParameter
import Desingularization.SemistableReduction.StableCharts.RegularParameters
import Desingularization.SemistableReduction.StableCharts.RegularityAtCenterStandardEtale
import Desingularization.SemistableReduction.EquivariantFamilies.AlgebraicIndependentResidues
import Desingularization.SemistableReduction.StableCharts.ChartPushDown
import Desingularization.SemistableReduction.StableCharts.TowerExtensionInverse
import Desingularization.SemistableReduction.SncBlowups.TowerExtensionInverse
universe u

namespace Desingularization.SemistableReduction.FormalFlows

open Desingularization.SemistableReduction.LocalMonomialization

namespace TowerExtensions

namespace ChartPushDown

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem hasGenericShiftDynamics : GenericShiftDynamics.HasGenericShiftDynamics (X := X) (Y := Y) := by
  intro Z hB hC hA hAk _ hGaussTupleAdjoin hGQ hg
  have := hC
  have := hA
  have := hAk
  exact ⟨GenericShiftDynamics.genericThirdParameter_of_largeField hB Z, CompatibleAutomorphisms.genericShiftMapsBallInto_of_exists_aut hB Z hGaussTupleAdjoin hGQ hg,
    CompatibleAutomorphisms.genericShiftMapsBallOnto_of_exists_aut hB Z hGaussTupleAdjoin hGQ hg⟩

theorem existsDynamics : ExistsDynamics (X := X) (Y := Y) :=
  existsDynamics_of_hasGenericShiftDynamics towerExtensionCompatible isGaussTuples hasGenericShiftDynamics

theorem existsRegularParameters : Specialization.RationalRankCharts.ExistsRegularParameters (X := X) (Y := Y) := by
  intro Z j hj hH
  have h := hH
  obtain ⟨hB, -, hA, hAk, -⟩ := h
  have := hA
  have := hAk
  exact Specialization.RationalRankCharts.existsRegularParameters_of_existsResidueIndependentAtCenter (Specialization.RationalRankCharts.regularAtCenterOfStandardEtale_of_isTrivialOnBase (ChartSubring.normValuation_algebraMap_eq_one hB))
    EquivariantActions.existsAlgebraicIndependentResiduesEqResidueTrdeg Z j hj hH

theorem existsChartPushDown_of_towerExtensionInverse (hTowerExtensionInverse : TowerExtensionInverse (X := X)) : Specialization.ExistsChartPushDown (X := X) (Y := Y) :=
  Specialization.RationalRankCharts.existsChartPushDown_of_existsRegularParameters existsRegularParameters (Specialization.RationalRankCharts.ProductChartMemLocalHenselization.of_towerExtensionInverse hTowerExtensionInverse)

theorem existsChartPushDown : Specialization.ExistsChartPushDown (X := X) (Y := Y) :=
  existsChartPushDown_of_towerExtensionInverse TowerExtensions.towerExtensionInverse

end ChartPushDown

end TowerExtensions

end Desingularization.SemistableReduction.FormalFlows
