import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFrameOfChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FrameOfRegularCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.VerticalResolutionFromStability
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem existsFrame_of_residueChartSpec_of_torusCondition [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hRC : ResidueChartSpec g) (hK : LevelModelStrictStability g) (hE : ResidueChartIsEtaleLogChart g)
    (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hVL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hNL : NormalizedBlowupAtEveryLevel g) : ExistsResidueFrame g :=
  existsFrame_of_residueChartSpec_of_cutRegular g hRC hK (goodUnitBoundaryOffLocus_of_residueChartSpec g hRC hE hBL hVL) hBL hVL hNL

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
