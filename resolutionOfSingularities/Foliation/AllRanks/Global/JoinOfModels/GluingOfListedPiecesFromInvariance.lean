import Foliation.AllRanks.Global.JoinOfModels.GluedOpenNearCentre

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep FoliationFreePatching

universe u

section
variable {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E}
  {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem midCentredInListedOpen_of_invariance (h3a : LocalGoodness.NormalizedBlowupOfListedPiece K F X π) (hMono : LocalGoodness.ListedPieceOfDominates K F X π)
    (hR7 : GluingIdealIsInvariant K F X π) : MidCentredInListedOpen K F X π := by
  intro hS ff hβ G hG hLa hLb ch hch w hw
  by_cases hψ : G.ψ w ≤ (G.windowStart : ℝ) + 3 / 5
  · exact exists_listedOpen_near_centre_of_le hS h3a hMono hR7 ff hβ G hG hLa hLb ch hch w hw hψ
  · exact exists_listedOpen_near_centre_of_ge hS h3a hMono hR7 ff hβ G hG hLa hLb ch hch w hw (by linarith)

end

theorem listedPiecesGlue_of_kummerLocal_of_invariance
    (h : ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K),
      LocalGoodness.GoodStarKummerChartLocal K F X π ∧ LocalGoodness.ListedPieceOfDominates K F X π ∧ LocalGoodness.NormalizedBlowupOfListedPiece K F X π ∧ GluingIdealIsInvariant K F X π) :
    ListedPiecesGlue.{u} :=
  listedPiecesGlue_of_kummerLocal_of_mono_of_midCentred fun k E _ _ _ _ K F X π => by
    obtain ⟨h1, h2, h3, h4⟩ := h k E K F X π
    exact ⟨h1, h2, midCentredInListedOpen_of_invariance h3 h2 h4⟩

end Foliation.AllRanks.Global.JoinOfModels
