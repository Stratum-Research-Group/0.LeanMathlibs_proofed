import Foliation.AllRanks.Global.Assembly.ChartAssemblyConditional
import Foliation.AllRanks.Global.Assembly.IntegralClosureGaloisStability
import Foliation.AllRanks.Global.Assembly.IntegralClosureFractionFieldProof

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem chartSubstepsImplyAbelianOrbifoldCharts_of_smoothOffDivisor_dominatesZeroLocus (H3 : IntegralClosureSmoothOffDivisor.{u}) (H4 : DominatesVanishingLocusIffEquationMemPrime.{u}) : ChartSubstepsImplyAbelianOrbifoldCharts.{u} :=
  chartSubstepsImplyAbelianOrbifoldCharts_of_glue integralClosureFractionField integralClosureGaloisStable H3 H4

end Foliation.AllRanks.Global.Assembly
