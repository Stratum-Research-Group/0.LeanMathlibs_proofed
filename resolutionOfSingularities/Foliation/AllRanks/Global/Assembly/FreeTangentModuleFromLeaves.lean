import Foliation.AllRanks.Global.Assembly.TangentFormsLogarithmic
import Foliation.AllRanks.Global.Assembly.TangentSGSplitAtBoundary

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem freeStronglyGoodTangentModule_of_span_on_off (hSp : TangentModuleSpannedByForms.{u}) (hOn : TangentModuleStronglyGoodOnBoundary.{u}) (hOff : TangentModuleStronglyGoodOffBoundary.{u}) : FreeStronglyGoodTangentModule.{u} :=
  freeStronglyGoodTangentModule_of_four_conclusions tangentFormsPreserveChartRing tangentFormsLogarithmicAlongBoundary hSp (tangentModuleStronglyGoodAtMaximal_of_on_off hOn hOff)

end Foliation.AllRanks.Global.Assembly
