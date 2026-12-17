import Foliation.AllRanks.Global.Stages.PieceShape
import Foliation.AllRanks.Global.Stages.MoveTransformsByKind
import Foliation.AllRanks.Global.Stages.NodeTransformOnClass
import Foliation.AllRanks.Global.Stages.NodeTransformExistsOnClassProved

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

theorem zigzagNextStage_of_piecesJoinOverFibreProductRingLevel {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hCore : PiecesJoinOverFibreProductRingLevel k E) (hBC : BaseChangeMoveTransformsJoin.{u}) (hRes : RestrictionMoveTransformsJoin.{u}) : ZigzagNextStage Good :=
  zigzagNextStage_of_pieces_node_baseChange_restriction Good (piecesJoinOverFibreProduct_of_ringCore Good hCore) (nodeTransformExists_of_onClass nodeTransformExistsOnClass) hBC hRes

end Foliation.AllRanks.Global.Stages

end
