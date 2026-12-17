import Desingularization.SemistableReduction.ResidueCharP.Dilatations.ValuativeGaussPointCharts
import Desingularization.SemistableReduction.FormDescent.Dilatations.GaussValuationCharts
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def LocalizationChartPropertiesOfNormalizationIsFG : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → LocalizationChartProperties g

theorem existsBoundingIdealNearClass_of_localizationChartProperties (T : ∀ (kk : Type u) [Field kk], RankOneBase kk → Prop) (hLocChartPropsOfNormalizationFG : LocalizationChartPropertiesOfNormalizationIsFG.{u}) (hV : ChartsAtGaussValuationOfPremises.{u} T) :
    ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
      Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableMonomialRefinement g → T kk g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n := by
  intro p _ kk _ _ _ g hr hg t st n
  exact existsBoundingIdealNearClass_of_chartsAtGaussValuation g (hLocChartPropsOfNormalizationFG p kk g hr).gauss (chartsWhenGaussPointHasSupport_of_localizationChartProperties g hr (hLocChartPropsOfNormalizationFG p kk g hr)) n (hV p kk g hr hg t st n)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
