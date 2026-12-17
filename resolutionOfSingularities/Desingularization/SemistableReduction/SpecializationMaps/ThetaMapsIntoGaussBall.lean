import Desingularization.SemistableReduction.EquivariantFamilies.ExtendedEmbeddingOrZero
import Desingularization.SemistableReduction.EquivariantFamilies.CenterSubalgebraExtension
import Desingularization.SemistableReduction.StableCharts.GenericShiftOfHenselization
import Desingularization.SemistableReduction.StableCharts.ChartSubringInclusions
import Desingularization.SemistableReduction.StableCharts.VariablesCloseOnSpecializedBall
import Desingularization.SemistableReduction.EquivariantFamilies.CenteredPointOverTranslate
import Desingularization.SemistableReduction.StableCharts.UnitBallProductChart
import Desingularization.SemistableReduction.StableCharts.SeparablePointValues
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.GaussBallIntoCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem isCentredPoint_val_secondChart (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x (productChartRing X.C₂ a).val := by
  refine ⟨fun f => ⟨?_, fun h => ?_⟩, fun i f hf => ?_⟩
  · exact BallPointLevels.norm_le_one_of_mem_productChartRing X.C₂ hGK f
  · rw [Subalgebra.coe_val]; exact h
  · rw [Subalgebra.coe_val, hf]

theorem val_secondChart_comp_inclusion : (productChartRing X.C₂ a).val.comp (Subalgebra.inclusion (BallPointLevels.firstChart_productChartRing_le_secondChart X)) = (productChartRing X.C₁ a).val := by
  ext f
  rw [AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val, Subalgebra.coe_inclusion]

theorem isRestrictionOfPoint_val_firstChart (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : BallPointLevels.IsRestrictionOfPoint X (productChartRing X.C₁ a).val :=
  ⟨BallPointLevels.firstChart_productChartRing_le_secondChart X, (productChartRing X.C₂ a).val, isCentredPoint_val_secondChart hGK, val_secondChart_comp_inclusion⟩

end
end Desingularization.SemistableReduction.EquivariantActions.GaussBallIntoCharts
