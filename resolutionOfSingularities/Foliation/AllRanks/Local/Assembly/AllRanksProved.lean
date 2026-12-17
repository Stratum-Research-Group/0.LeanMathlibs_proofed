import Foliation.AllRanks.Local.Assembly.AllRanksFromNewChart
import Foliation.AllRanks.Local.Assembly.ValidDataFromValuation
import Foliation.AllRanks.Local.Slicing.NewChartFreeStronglyGood

universe u

namespace Foliation.AllRanks.Local.Assembly

open Statement.RationalCharts Slicing

theorem isFreeStronglyGoodAt_NewChartForAllFields_holds : FreeStronglyGoodAtLiftedChartForAllFields.{u} := fun k Ω _ _ _ _ _ => newChart_freeStronglyGoodAt k Ω

theorem rationalChartsExistAllDims_holds : Statement.RationalChartsExistAllDims.{u} := rationalChartsExistAllDims_of_isFreeStronglyGoodAt_NewChartForAllFields isFreeStronglyGoodAt_NewChartForAllFields_holds

theorem relativeUniformization_holds : RelativeUniformization.{u} := relativeUniformization_of_isFreeStronglyGoodAt_NewChartForAllFields isFreeStronglyGoodAt_NewChartForAllFields_holds

end Foliation.AllRanks.Local.Assembly
