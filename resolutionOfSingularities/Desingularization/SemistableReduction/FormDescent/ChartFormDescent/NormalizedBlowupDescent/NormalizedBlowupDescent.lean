import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.BlowupDescent
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.BlowupChartDescent
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ChartFormDescent.NormalizedBlowupDescent.ChartPointCoherence
import Desingularization.SemistableReduction.FormDescent.ChartFormDescent.ChartFormDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem normalizedBlowupCommutesWithFormDescent_of_overSubfield (hO : ChartPointCoherenceOfCharP.{u}) (hL : CoherentAtEveryLevel.{u}) (hs : ExistsFormModelOfDefinedOverForm.{u}) (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hD : LinearIndepOverFieldFormOverSubfield.{u})
    (h1 : AdjoinHasFormOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (h5 : ExistsPrimeLyingOverOverSubfield.{u}) (hN : FormOfNormalizationEqIntegralClosureOverSubfield.{u}) : NormalizedBlowupCommutesWithFormDescent.{u} :=
  normalizedBlowupCommutesWithFormDescent_of_idealDescends hO hL hs (idealDescends hS hD h1 h4 h5) (blowupCommutesWithDescent h4 h5 (blowupChartDescends hS hD h1 h4 h5 hN))

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
