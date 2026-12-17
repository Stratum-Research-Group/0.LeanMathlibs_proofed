import Foliation.AllRanks.Global.Stages.NextSystemFromConstruction
import Foliation.AllRanks.Global.Stages.NextSystemConstruction

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Resolution

universe u

theorem piecesFormNextSystem {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) :
    PiecesFormNextSystem Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx w N hw hN hcov he hJs
  exact exists_nextStageSys Good K F X π V Y CS P Yi sys v j e N' c hctx w N hw hN hcov he hJs

theorem nextSystemConstructible_of_zigzagNextStage {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hZ : ZigzagNextStage Good) : NextSystemConstructible Good :=
  nextSystemConstructible_of_piecesFormNextSystem Good (piecesFormNextSystem Good) hZ

end Foliation.AllRanks.Global.Stages

end
