import Foliation.AllRanks.Local.Assembly.AllRanksFromNewChart

universe u

namespace Foliation.Main.Conditional

theorem rationalChartsExistAllDims_of_isFreeStronglyGoodAt_of_newChartForAllFields (h : AllRanks.Local.Assembly.FreeStronglyGoodAtLiftedChartForAllFields.{u}) : Statement.RationalChartsExistAllDims.{u} := AllRanks.Local.Assembly.rationalChartsExistAllDims_of_isFreeStronglyGoodAt_NewChartForAllFields h

theorem relativeUniformization_of_isFreeStronglyGoodAt_of_newChartForAllFields (h : AllRanks.Local.Assembly.FreeStronglyGoodAtLiftedChartForAllFields.{u}) : Statement.RationalCharts.RelativeUniformization.{u} := AllRanks.Local.Assembly.relativeUniformization_of_isFreeStronglyGoodAt_NewChartForAllFields h

end Foliation.Main.Conditional
