import Foliation.AllRanks.Global.LocalGoodness.KummerChartAddition
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceCriteria
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceRestriction
import Foliation.AllRanks.Global.LocalGoodness.FrameChangeFields
import Foliation.AllRanks.Global.EtaleSpreading.AdaptedNbhdStatements

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem normalizationIn_adjoinRoots_eq_kummerChart_empty (hS : FoliationSetting K F X π) (ff : FrameData K F X π) (A : Subalgebra k K) :
    InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K ff.roots ff.rootDegree) =
      KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.elim0 : Fin 0 → K)) (Fin.elim0 : Fin 0 → ℕ) := by
  have : IsAlgClosed k := hS.1
  have h0 : toEFamily (Fin.elim0 : Fin 0 → K) = (Fin.elim0 : Fin 0 → E) := funext fun i => i.elim0
  have hF := KummerCharts.kummerField_empty_eq_kummerExtension K (toEFamily ff.equations) ff.roots ff.rootDegree (fun i => ff.roots_pow i)
    (fun z hz => KummerCharts.mem_intermediateField_of_pow_eq_one K ff.rootDegree_pos hz)
  rw [h0]
  unfold KummerCharts.kummerChart InvariantIdeals.normalizationIn
  rw [hF]

theorem emptyListIsListedPiece_of_goodStarCover (h4 : EtaleSpreading.AdaptedNbhdIsPreGood K F X π) (hL0ba : ListedPieceOfGoodStarCover K F X π) : EmptyListIsListedPiece K F X π := by
  intro hS ff V hV
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hVξ : IsListedPiece ff ff.Vξ DivisorList.empty := by
    have hT : ff.IsFrameOpen ff.Vξ := isFrameOpen_of_subset_adaptedNbhd K F X π hS ff ff.Vξ ⟨subset_rfl, ff.isOpenIn_adaptedNbhd.2⟩
    refine hL0ba hS ff ff.Vξ DivisorList.empty (isFrameList_empty ff hT) fun R hR => ?_
    obtain ⟨A, hA, hRA, hAV, hgc⟩ := (h4 hS ff.toStrongVGPoint ff.Vξ (EtaleSpreading.frame_isAdaptedNbhd ff)).2 R hR
    refine ⟨A, Fin.elim0, isTrivializedAffine_empty hA hAV, hRA, ?_⟩
    have hgc' : InvariantIdeals.IsFoliationGoodProjective K F (InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K ff.roots ff.rootDegree)) (piGens K X π A) :=
      isFoliationGoodProjective_of_isGood hgc.2
    rw [normalizationIn_adjoinRoots_eq_kummerChart_empty hS ff A] at hgc'
    exact hgc'
  exact isListedPiece_restrict K F X π hS ff ff.Vξ V DivisorList.empty hVξ hV

theorem emptyListKummerChartGoodStar_of_goodStarCover (h4 : EtaleSpreading.AdaptedNbhdIsPreGood K F X π) (hL0ba : ListedPieceOfGoodStarCover K F X π) :
    NormalizationGoodOnAdaptedNbhd K F X π := by
  intro hS ff A hA hAV
  exact (emptyListIsListedPiece_of_goodStarCover h4 hL0ba hS ff ff.Vξ ⟨subset_rfl, ff.isOpenIn_adaptedNbhd.2⟩).2 A Fin.elim0
    (isTrivializedAffine_empty hA hAV)

theorem emptyListKummerChartGoodStar_of_goodStarLocal_changeTriv (h4 : EtaleSpreading.AdaptedNbhdIsPreGood K F X π) (hg0 : GoodStarLocal K F X π)
    (hKD : TrivializedAffineKummerData K F X π) (hCh : GoodStarIndepOfTrivialisation K F X π) : NormalizationGoodOnAdaptedNbhd K F X π :=
  emptyListKummerChartGoodStar_of_goodStarCover h4 (isListedPiece_of_goodStar_cover K F X π hg0 hKD hCh)

end Foliation.AllRanks.Global.LocalGoodness
