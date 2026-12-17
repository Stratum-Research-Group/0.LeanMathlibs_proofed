import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GaussValuationCharts
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelFormUniqueness
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelFunctionField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.MinimalGeneratorsExistence
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormOfResidueField
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure SmoothGenericFiberHypotheses {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  chart_localization_premises : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLocalizationPremises g
  bad : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal g.vE
  gauss : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussPointInClass g.vE
  restrict : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsRestrictedFrameWithBoundaryImage g.vE
  resType : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RestrictedFrameTypeDropsOfCoherent g.vE
  delSt : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorsIdealStable g.vE
  cutBasic : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal g.vE
  jacCut : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary g.vE
  cut_at_large_level : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelCutOfJacobian g
  noMem : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChainFamiliesEmptyOfHorizontal g
  jac : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsGoodBlowupPrincipal g
  refine : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMatchedSemistableRefinementOfPremises g
  desc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DilatationDescentOfPremise g
  up : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelHypothesesImplySncBlowup g
  locY : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsBlowupLocalizationOfChartLocalizationPremises g
  openN : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSeeingIdealOnOpenNeighborhoodOfPremises g

theorem chartLocalizationHypotheses_of_smoothGenericFiberHypotheses {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberHypotheses g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLocalizationHypotheses g :=
  { chartLocalizationPremises := h.chart_localization_premises, bad := h.bad, gauss := h.gauss, restrict := h.restrict, resType := h.resType,
    delSt := h.delSt, levelCutExists := h.cut_at_large_level, jacCut := h.jacCut, noMem := h.noMem,
    resF := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueField_isFunctionField g, minGen := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsMinimalGenerators_of_cutConsequencesOfHorizontal g h.cutBasic, jac := h.jac,
    refine := h.refine, desc := h.desc, up := h.up, locY := h.locY, openN := h.openN }

def SmoothGenericFiberHypothesesOverAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberHypotheses g

theorem existsBoundingIdealNear_of_smoothGenericFiber_of_dilation (T : ∀ (kk : Type u) [Field kk], Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk → Prop) (hSmoothGenericFiber : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberHypothesesOverAllGrounds.{u}) (hLevelTowerAlgClosed : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerPropertiesOfAlgClosed.{u}) (hsp : Desingularization.SemistableReduction.LevelSubrings.EventuallySpreadingOutExists.{u})
    (hdn : _root_.Desingularization.SemistableReduction.LevelSubrings.EventuallyExistsIdealForm.{u}) (hd : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DilationOfAlgClosedPosChar.{u}) (hV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GaussValuationChartsOfHypotheses.{u} T) :
    ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → T kk g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forall_chartsAll_of_chartsVal T (fun p _ kk _ _ _ g => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartLocalizationHypotheses_of_smoothGenericFiberHypotheses g (hSmoothGenericFiber p kk g)) hLevelTowerAlgClosed
    ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_form_of_residueField, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_unique, hsp, hdn⟩ hd hV

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
