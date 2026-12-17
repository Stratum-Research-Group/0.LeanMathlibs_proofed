import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.BoundingIdealOfSmoothGenericFiber
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.SncBlowupOfLevelHypotheses
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.NormalizationSpreading
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.BlowupLocalizationPerfectField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.HorizontalClosureCoherence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.PrincipalGoodBlowup
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizedBlowupSpreadsOut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EventualSpreadingOut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EventualIdealForm
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

structure SmoothGenericFiberValuationLemmas {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  chart_localization_premises : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLocalizationPremises g
  bad : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal g.vE
  gauss : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussPointInClass g.vE
  restrict : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsRestrictedFrameWithBoundaryImage g.vE
  resType : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.RestrictedFrameTypeDropsOfCoherent g.vE
  delSt : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MinorsIdealStable g.vE
  cutBasic : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal g.vE
  jacCut : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary g.vE
  logSee : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsMonomialBlowupOnGoodLocus g.vE
  patching : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StandingHypotheses g.vE

structure LevelFormHypotheses {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop where
  noMem : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChainFamiliesEmptyOfHorizontal g
  closure_horizontal_coherent : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalClosureIdealIsCoherent g
  cut_at_large_level : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelCutOfJacobian g
  refine : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMatchedSemistableRefinementOfPremises g
  normalization_level_form : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationSpreadsOut g
  levelIdeal_invariant : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TorusInvariantIdealOfLevel g
  jacobian_colon_principal_descends : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianColonPrincipalDescends g

theorem smoothGenericFiberHypotheses_of_valuationLemmas_of_levelForm (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb]
    (ho : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberValuationLemmas g) (hn : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormHypotheses g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberHypotheses g :=
  { chart_localization_premises := ho.chart_localization_premises, bad := ho.bad, gauss := ho.gauss, restrict := ho.restrict, resType := ho.resType, delSt := ho.delSt,
    cutBasic := ho.cutBasic, jacCut := ho.jacCut, cut_at_large_level := hn.cut_at_large_level,
    noMem := hn.noMem,
    jac := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsGoodBlowupPrincipal_of_standingHypotheses g ho.patching ho.chart_localization_premises.base ho.chart_localization_premises.var ho.chart_localization_premises.idls ho.chart_localization_premises.normalizedBlowup ho.chart_localization_premises.ptf ho.chart_localization_premises.model ho.chart_localization_premises.seeCalc ho.logSee,
    refine := hn.refine, desc := fun _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.descent_of_normalizedBlowupSpreadsOutOfSpaceIsOfLevel p kk g hn.normalization_level_form hn.levelIdeal_invariant hn.jacobian_colon_principal_descends Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupSpreadsOutOfSpaceIsOfLevel,
    up := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelHypothesesImplySncBlowup_of_modelProperties p kk g ho.chart_localization_premises.model ho.chart_localization_premises.idls, locY := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsBlowupLocalization_of_perfectBaseField g, openN := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsSeeingIdealOnOpenNeighborhood_of_horizontalClosure g hn.closure_horizontal_coherent }

def SmoothGenericFiberValuationLemmasOverAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberValuationLemmas g
def LevelFormHypothesesOverAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormHypotheses g

theorem existsBoundingIdealNear_of_valuationLemmas_of_levelForm (T : ∀ (kk : Type u) [Field kk], Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk → Prop) (ho : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SmoothGenericFiberValuationLemmasOverAllGrounds.{u}) (hn : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFormHypothesesOverAllGrounds.{u}) (hLevelTowerProperties : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelTowerPropertiesOfAlgClosed.{u})
    (hV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GaussValuationChartsOfHypotheses.{u} T) :
    ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → T kk g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsBoundingIdealNear_of_smoothGenericFiberHypotheses T (fun p _ kk _ _ _ g => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smoothGenericFiberHypotheses_of_valuationLemmas_of_levelForm p kk g (ho p kk g) (hn p kk g)) hLevelTowerProperties Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallySpreadingOutExists Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eventuallyExistsIdealForm hV

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
