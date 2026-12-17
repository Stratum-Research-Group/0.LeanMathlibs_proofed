import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.BlowupDescent
import Desingularization.SemistableReduction.GroundFieldChange.SubfieldDescent.ChartCoverConditions.CharZeroGroundValuation

open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

theorem blowup_commutes_with_descent_to_subfield (hO : CharZeroGroundValuationImplication.{u}) (hL : CoherentAtEveryLevel.{u}) (hs : ExistsFormModelOfDefinedOverForm.{u}) (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hD : LinearIndepOverFieldFormOverSubfield.{u})
    (h1 : AdjoinHasFormOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (h5 : ExistsPrimeLyingOverOverSubfield.{u}) (hN : FormOfNormalizationEqIntegralClosureOverSubfield.{u}) : BlowupCommutesWithDescentToSubfield.{u} := by
  have hIdl := idealDescends hS hD h1 h4 h5
  have hBlc := blowupChartDescends hS hD h1 h4 h5 hN
  have hPts := blowupCommutesWithDescent h4 h5 hBlc
  exact conclusion_of_five_conditions hO hL hs hIdl hPts

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
