import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.CenteredPointLyingOverTheta
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushMapsBall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingNorms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.SeparabilityOverCenterLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.GaussTupleCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem isCentredPoint_secondChart_val_of_isGaussTuple (hGK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) X.C₂.x (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a).val := by
  refine ⟨fun f => ⟨?_, fun h => ?_⟩, fun i f hf => ?_⟩
  · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_le_one_of_mem_productChartRing X.C₂ hGK f
  · rw [Subalgebra.coe_val]
    exact h
  · rw [Subalgebra.coe_val, hf]

theorem secondChart_val_comp_inclusion : (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a).val.comp (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X)) = (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a).val := by
  ext f
  rw [AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val, Subalgebra.coe_inclusion]

theorem isRestrictionOfPoint_firstChart_val_of_isGaussTuple (hGK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.IsRestrictionOfPoint X (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a).val :=
  ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X, (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a).val, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.GaussTupleCharts.isCentredPoint_secondChart_val_of_isGaussTuple hGK, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.GaussTupleCharts.secondChart_val_comp_inclusion⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.GaussTupleCharts
