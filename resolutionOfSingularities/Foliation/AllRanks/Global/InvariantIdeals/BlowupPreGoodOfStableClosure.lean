import Foliation.AllRanks.Global.InvariantIdeals.BlowupPreGoodOfChart
import Foliation.AllRanks.Global.InvariantIdeals.BlowupChartGoodCover

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

theorem nbl_isPreGood_of_integralClosure_stable (h6e : InvariantIdealStableOnEveryCover.{u}) : NormalizedBlowupPreGood.{u} :=
  nbl_isPreGood_of_isGoodAdmissibleCover (nbl_isGoodAdmissibleCover_of_integralClosure_stable h6e)

theorem nbl_isPreGood_and_isGoodAdmissibleCover_of_integralClosure_stable (h6e : InvariantIdealStableOnEveryCover.{u}) : NormalizedBlowupOfInvariantPreGood.{u} :=
  normalizedBlowupOfInvariantPreGood_of_preGood_of_chartGoodCover (nbl_isPreGood_of_integralClosure_stable h6e) (nbl_isGoodAdmissibleCover_of_integralClosure_stable h6e)

end Foliation.AllRanks.Global.InvariantIdeals
