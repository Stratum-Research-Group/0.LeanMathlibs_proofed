import Foliation.AllRanks.Local.Assembly.RemainingInputsClosure

universe u

namespace Foliation.AllRanks.Local.Assembly

open Statement.RationalCharts Slicing

def FreeStronglyGoodAtLiftedChartForAllFields : Prop :=
  ∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω], LiftedChartIsFreeStronglyGood k Ω

theorem rationalChartsExistAllDims_of_isFreeStronglyGoodAt_NewChartForAllFields (h : FreeStronglyGoodAtLiftedChartForAllFields.{u}) : Statement.RationalChartsExistAllDims.{u} := rationalChartsExistAllDims_of_remainingInputs ⟨h⟩

theorem relativeUniformization_of_isFreeStronglyGoodAt_NewChartForAllFields (h : FreeStronglyGoodAtLiftedChartForAllFields.{u}) : RelativeUniformization.{u} := relativeUniformization_of_remainingInputs ⟨h⟩

end Foliation.AllRanks.Local.Assembly
