import Foliation.AllRanks.Global.Stages.ZigzagStepFromGaloisTwist
import Foliation.AllRanks.Global.Stages.GaloisTwistOfConjugatePrimes
import Foliation.AllRanks.Global.Stages.ConjugatePrimesOverFiniteSubfield
import Foliation.AllRanks.Global.Stages.ChartRestrictionZigzag
import Foliation.AllRanks.Global.Stages.RestrictionMoveTransforms

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

theorem primesOverConjugateInIntegralClosure_holds : PrimesOverConjugateInIntegralClosure.{u} :=
  primesOverConjugateInIntegralClosure_of_primesOverConjugateOnFiniteSubfield fun P1 P2 _ _ h F _ => primesOverConjugateOnFiniteSubfield P1 P2 h F

theorem galoisTwistIntoLocalRingExists_holds : GaloisTwistIntoLocalRingExists.{u} :=
  galoisTwistIntoLocalRingExists_of_primesOverConjugate primesOverConjugateInIntegralClosure_holds

theorem piecesJoinOverFibreProductRingLevel (k E : Type u) [Field k] [Field E] [Algebra k E] : PiecesJoinOverFibreProductRingLevel k E :=
  piecesJoinOverFibreProductRingLevel_of_galoisTwistIntoLocalRingExists galoisTwistIntoLocalRingExists_holds k E

theorem piecesJoinOverFibreProduct {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : PiecesJoinOverFibreProduct Good :=
  piecesJoinOverFibreProduct_of_ringCore Good (piecesJoinOverFibreProductRingLevel k E)

theorem zigzagNextStage_of_baseChangeMoveTransformsJoin {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hBC : BaseChangeMoveTransformsJoin.{u}) : ZigzagNextStage Good :=
  zigzagNextStage_of_galoisTwistIntoLocalRingExists Good galoisTwistIntoLocalRingExists_holds hBC (restrictionMoveTransformsJoin_of_chart chartRestrictionTransformsJoin hBC)

end Foliation.AllRanks.Global.Stages

end
