import Foliation.AllRanks.Global.LocalGoodness.ListedPieceBasics
import Foliation.AllRanks.Global.LocalGoodness.ListNonVacuity

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def NormalizationGoodOnAdaptedNbhd (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (A : Subalgebra k K), IsAffineChart A → spec A ⊆ ff.Vξ →
    InvariantIdeals.IsFoliationGoodProjective K F
      (KummerCharts.kummerChart K (Statement.mapToExtension K A) (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.elim0 : Fin 0 → K)) (Fin.elim0 : Fin 0 → ℕ))
      (piGens K X π A)

theorem emptyList_isListedPiece_of_normalisationGood (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (h4 : NormalizationGoodOnAdaptedNbhd K F X π) : EmptyListIsListedPiece K F X π := by
  intro hS ff V hV
  refine ⟨isFrameList_empty ff (isFrameOpen_of_subset_adaptedNbhd K F X π hS ff V hV), fun A h htr => ?_⟩
  have hh : h = (Fin.elim0 : Fin 0 → K) := funext (fun i => i.elim0)
  subst hh
  exact h4 hS ff A htr.1 (htr.2.1.trans hV.1)

end Foliation.AllRanks.Global.LocalGoodness
