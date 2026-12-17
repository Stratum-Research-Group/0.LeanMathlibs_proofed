import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.PullbackSecondExtensionFalse
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometryCentredPoints
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.LetterVarNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointChartFourOfConst
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedParamValueBounds
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem exists_isHenselianFunction_of_mem_firstChart_ring [CompleteSpace Ω] [IsAlgClosed Ω] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g)
    {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A) :
    ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ∃ F, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g.symm (Z.Qb f) := by
  intro f hC
  let b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ := ⟨⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hC⟩, hC⟩
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pullbackSecondExtensionFalse hA b, ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pullbackSecondExtensionFalse_isHenselianFunctionWithResidue Z hA b⟩, ?_⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pullbackSecondExtensionFalse_apply_val_eq_symm Z g hg hA b]

theorem norm_shiftedParamValues_le_one (cv : Fin X.e → Ω) (hc : ∀ i, ‖cv i‖ ≤ 1) : ∀ i, ‖Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y cv i‖ ≤ 1 := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues, Fin.append_left]
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_param_eq_one Y i]
  · simp only [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues, Fin.append_right]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_letterVar Y i]
    · rw [norm_neg]; exact hc i

theorem norm_shiftedParamValues_evalConstantsAtRatio_le_one (_hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    (c : Fin X.e → Polynomial k) (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) :
    ∀ i, ‖Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c) i‖ ≤ 1 :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedParamValueBounds.norm_shiftedParamValues_le_one _ fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.norm_evalConstantsAtRatio_le_one Z hj c hc1 i

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedParamValueBounds
