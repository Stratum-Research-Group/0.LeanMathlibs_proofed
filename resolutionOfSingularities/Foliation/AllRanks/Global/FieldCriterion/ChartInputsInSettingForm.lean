import Foliation.AllRanks.Global.FieldCriterion.TowerClaimAssembly
import Foliation.AllRanks.Global.FieldCriterion.EtaleChartPrimeOverPoint
import Foliation.AllRanks.Global.FieldCriterion.ClosedPointBelowBlowup
import Foliation.AllRanks.Global.FieldCriterion.ConjugateChartsUnderAutomorphism
import Foliation.AllRanks.Global.FieldCriterion.NormalizationLocalTransport

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem etaleChartPrimeLiesOverPoint_setting [Desingularization.PerfectBaseField k] : EtaleChartPrimeLiesOverPoint' K := etaleChartPrimeLiesOverPoint K

theorem pointBelowClosedPointIsClosed_setting [IsAlgClosed k] [Desingularization.PerfectBaseField k] : PointBelowClosedPointIsClosed' K X π :=
  pointBelowClosedPointIsClosed K X π

theorem systemChartLocalIsNormalizationLocal_setting : SystemChartLocalIsNormalizationLocal K X π := systemChartLocalIsNormalizationLocal K X π

theorem normalizationLocalAfterConjugateEtale_setting_of_alongEtale [Desingularization.PerfectBaseField k] (h : NormalizationLocalAlongEtale K) : NormalizationLocalAfterConjugateEtale' K X π :=
  normalizationLocalAfterConjugateEtale_of_alongEtale K X π h

theorem chartFieldKummerForm_of_localFieldComparisonAtClosedPoint_compatibleNbhdTransport_newRootInCompatibleField_normalizationLocalAlongEtale (hLF : LocalFieldComparisonAtClosedPoint K X π) (h3 : CompatibleNbhdTransport K X π) (h4 : NewRootInCompatibleField K F X π)
    (hZ : EtaleChartLocalIsNormalizationLocal' K X π) (hZE : NormalizationLocalAlongEtale K) : ChartFieldKummerForm K F X π := by
  intro hS
  haveI : IsAlgClosed k := hS.1
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  exact chartFieldKummerForm_of_six_inputs' K F X π hLF h3 h4 (etaleChartPrimeLiesOverPoint_setting K) hZ (pointBelowClosedPointIsClosed_setting K X π)
    (normalizationLocalAfterConjugateEtale_setting_of_alongEtale K X π hZE) hS

end Foliation.AllRanks.Global.FieldCriterion
