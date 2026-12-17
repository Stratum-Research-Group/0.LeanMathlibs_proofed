import Foliation.AllRanks.Global.FieldCriterion.ConjugateEtaleCharts
import Foliation.AllRanks.Global.FieldCriterion.PrimeSetsOfSubalgebras

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem chartFieldKummerForm_of_six_inputs (hLF : LocalFieldComparisonAtClosedPoint K X π) (h3 : CompatibleNbhdTransport K X π) (h4 : NewRootInCompatibleField K F X π)
    (hPt : EtaleChartPrimeLiesOverPoint' K) (hCl : PointBelowClosedPointIsClosed' K X π) (hZB : NormalizationLocalAfterConjugateEtale' K X π) : ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_generic_inputs' K F X π hLF (unitRootInCompatibleNbhd_holds K X π) h3 h4 hPt (systemChartLocalIsNormalizationLocal K X π) hCl hZB

theorem chartFieldKummerForm_of_six_inputs' (hLF : LocalFieldComparisonAtClosedPoint K X π) (h3 : CompatibleNbhdTransport K X π) (h4 : NewRootInCompatibleField K F X π)
    (hPt : EtaleChartPrimeLiesOverPoint' K) (_hZ : EtaleChartLocalIsNormalizationLocal' K X π) (hCl : PointBelowClosedPointIsClosed' K X π) (hZB : NormalizationLocalAfterConjugateEtale' K X π) :
    ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_six_inputs K F X π hLF h3 h4 hPt hCl hZB

end Foliation.AllRanks.Global.FieldCriterion
