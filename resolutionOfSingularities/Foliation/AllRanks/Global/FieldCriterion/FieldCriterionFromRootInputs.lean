import Foliation.AllRanks.Global.FieldCriterion.TowerClaimAssembly
import Foliation.AllRanks.Global.FieldCriterion.ValuationRingsContainingNormalisations
import Foliation.AllRanks.Global.FieldCriterion.RootStepFromLocalEquation

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem chartFieldKummerForm_of_localEquation_rootOfUnit_normalizationBridge (hLF : LocalFieldComparisonAtClosedPoint K X π) (hR1 : LocalEquationAssociatedToPower K F X π) (hR2 : UnitRootInRefinedEtaleNbhd K X π)
    (hPt : EtaleChartPrimeLiesOverPoint' K) (hCl : PointBelowClosedPointIsClosed' K X π)
    (hZB : NormalizationLocalAfterConjugateEtale' K X π) : ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_six_inputs K F X π hLF (compatibleNbhdTransport_holds K X π) (newRootInCompatibleField_of_localEquation_of_rootOfUnit K F X π hR1 hR2) hPt hCl hZB

end Foliation.AllRanks.Global.FieldCriterion
