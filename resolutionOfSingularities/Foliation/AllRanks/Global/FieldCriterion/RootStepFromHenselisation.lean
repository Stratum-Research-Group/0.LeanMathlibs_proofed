import Foliation.AllRanks.Global.FieldCriterion.FieldCriterionFromRootInputs
import Foliation.AllRanks.Global.FieldCriterion.DivisionInIntegralEquations
import Foliation.AllRanks.Global.FieldCriterion.ChartInputsInSettingForm
import Foliation.AllRanks.Global.FieldCriterion.NormalizationLocalAlongEtaleMap

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem newRootInCompatibleField_of_unitRootInRefinedEtaleNbhd (h2 : UnitRootInRefinedEtaleNbhd K X π) : NewRootInCompatibleField K F X π :=
  newRootInCompatibleField_of_localEquation_of_rootOfUnit K F X π (localEquationAssociatedToPower K F X π) h2

theorem chartFieldKummerForm_of_rootOfUnit_of_normalizationLocalAlongEtale (hLF : LocalFieldComparisonAtClosedPoint K X π) (h2 : UnitRootInRefinedEtaleNbhd K X π) (hZE : NormalizationLocalAlongEtale K) :
    ChartFieldKummerForm K F X π := by
  intro hS
  haveI : IsAlgClosed k := hS.1
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  exact chartFieldKummerForm_of_six_inputs K F X π hLF (compatibleNbhdTransport_holds K X π) (newRootInCompatibleField_of_unitRootInRefinedEtaleNbhd K F X π h2)
    (etaleChartPrimeLiesOverPoint_setting K) (pointBelowClosedPointIsClosed_setting K X π) (normalizationLocalAfterConjugateEtale_setting_of_alongEtale K X π hZE) hS

theorem chartFieldKummerForm_of_localFieldComparisonAtClosedPoint_of_rootOfUnit (hLF : LocalFieldComparisonAtClosedPoint K X π) (h2 : UnitRootInRefinedEtaleNbhd K X π) : ChartFieldKummerForm K F X π := by
  intro hS
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  exact chartFieldKummerForm_of_rootOfUnit_of_normalizationLocalAlongEtale K F X π hLF h2 (normalizationLocalAlongEtale K) hS

end Foliation.AllRanks.Global.FieldCriterion
