import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeGoodCoverProof
import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeStabilityClause

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

theorem etaleBaseChangeGoodCover : EtaleBaseChangeGoodCover.{u} := etaleBaseChangeGoodCover_unfolded

theorem etaleBaseChangeGoodCoverStable : EtaleBaseChangeGoodCoverStable.{u} := etaleBaseChangeGoodCoverStable_of_etaleBaseChangeGoodCover etaleBaseChangeGoodCover

end Foliation.AllRanks.Global.InvariantIdeals
