import Desingularization.SemistableReduction.SemistableReductionOfLocalUniformization
import Desingularization.EquivalentForms.SemistableDefinitionsComparison

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

theorem semistableReductionResidueCharZero_of_strengthened (h : SemistableReductionEtaleLocallyStandardOfResidueCharZero.{u}) :
    Desingularization.SemistableReductionResidueCharZero.{u} :=
  fun O _ _ _ h0 => Desingularization.semistableReduction_of_ssrPlus O (h O h0)

theorem semistableReductionResidueCharZero_of_strictLogResolutionTheorem (hN : GaussRingIntegralClosureFiniteOfCharZero.{u}) (hQE : Desingularization.SemistableModelConstruction.ToricModels.NoetherianQuasiExcellentOfResidueCharZero.{u})
    (hLR : Desingularization.StrictLogResolutionTheorem.{u}) (hH : Desingularization.SemistableModelConstruction.ToricModels.LogResolutionHypothesesOfSpecialFiber.{u}) (hK : Desingularization.SemistableModelConstruction.ToricModels.ExistsKummerNormalizedBaseChange.{u})
    (hD : GoodNormalizedBlowupOfLocallyToricModel.{u}) (hS : exists_semistableRefinement_charZero.{u}) (hW : ExistsSemistableBlowupFormOfRefinement.{u}) (hLD : ExistsLogChartsOfSemistableBlowupForm.{u})
    (hBr : SemistableReductionEtaleLocallyStandardOfLogCharts.{u}) : Desingularization.SemistableReductionResidueCharZero.{u} :=
  semistableReductionResidueCharZero_of_strengthened (strongSemistableReduction_residueCharZero_of_noDefect hN hQE hLR hH hK hD hS hW hLD hBr)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
