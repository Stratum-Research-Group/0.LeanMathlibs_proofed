import Foliation.AllRanks.Global.JoinOfModels.GluingTwoListedPieces
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceStatements

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.LogRegularModels Compat.Torification Curves.GlobalStep

universe u

def EffectiveDivisorList.toDivList {k K : Type u} [Field k] [Field K] [Algebra k K] (La : EffectiveDivisorList k K) : LocalGoodness.DivisorList k K :=
  ⟨La.length, La.ideal, La.order⟩

theorem EffectiveDivisorList.toDivList_t {k K : Type u} [Field k] [Field K] [Algebra k K] (La : EffectiveDivisorList k K) :
    La.toDivList.length = La.length := rfl

theorem EffectiveDivisorList.toDivList_D {k K : Type u} [Field k] [Field K] [Algebra k K] (La : EffectiveDivisorList k K) :
    La.toDivList.divisor = La.ideal := rfl

theorem EffectiveDivisorList.toDivList_e {k K : Type u} [Field k] [Field K] [Algebra k K] (La : EffectiveDivisorList k K) :
    La.toDivList.order = La.order := rfl

def FrameReducedIdealIsIdeal : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K),
    LocalGoodness.FoliationSetting K F X π → ∀ ff : LocalGoodness.FrameData K F X π, IsCoherentIdeal ff.model ff.β

def ListedPiecesGlue : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K),
    LocalGoodness.FoliationSetting K F X π → ∀ ff : LocalGoodness.FrameData K F X π,
      ListedPiecesGlueRel ff.model ff.β (fun V La => LocalGoodness.IsListedPiece ff V La.toDivList)

theorem listedPiecesGlue_apply (hβ : FrameReducedIdealIsIdeal.{u}) (h : ListedPiecesGlue.{u}) (k E : Type u) [Field k] [CharZero k] [Field E]
    [Algebra k E] (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (hS : LocalGoodness.FoliationSetting K F X π) (ff : LocalGoodness.FrameData K F X π) (G : ListedPiecesGluingData ff.model ff.β) (hG : G.IsValid)
    (ha : LocalGoodness.IsListedPiece ff G.pieceA G.listA.toDivList) (hb : LocalGoodness.IsListedPiece ff G.pieceB G.listB.toDivList)
    (ch : GluingExponents) (hch : G.IsAdmissible ch) :
    ∃ Vst : Model k K, G.IsGluedOpen ch Vst ∧ LocalGoodness.IsListedPiece ff Vst (G.gluedList ch).toDivList :=
  h k E K F X π hS ff ff.isNormalVariety (hβ k E K F X π hS ff) G hG ha hb ch hch

end Foliation.AllRanks.Global.JoinOfModels
