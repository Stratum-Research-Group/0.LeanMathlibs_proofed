import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ExceptionalIdealCover
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BlowupPointOnResidueChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.PhiCovering
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GeneratedOnChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RadicalsOfSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation

open Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk]

theorem normalizedResiduePoint_of_residueChartSpec [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hB : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation)
    (hN : NormalizedBlowupAtEveryLevel g) (hRC : ResidueChartSpec g) (hResidueImageNormal : ResidueImageNormalOfPhiEqTop g) (hPG : PreimageIdealGeneratedBySections g) : ExistsExponentsBlowupPoint g :=
  Desingularization.SemistableReduction.LevelIdeals.Dilatation.existsExponentsBlowupPoint_of_blowupPointOnChart g hRC (Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.phiCovers_of_varietyProperties g hB hV hN)
    (Desingularization.SemistableReduction.LevelIdeals.Dilatation.residueCondition_of_residueImageNormal g hB hRC hResidueImageNormal) (Desingularization.SemistableReduction.LevelIdeals.Dilatation.blowupPointOnChart_of_residueChartSpec g hB hRC hPG)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
