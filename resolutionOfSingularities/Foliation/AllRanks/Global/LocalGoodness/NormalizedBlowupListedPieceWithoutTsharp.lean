import Foliation.AllRanks.Global.LocalGoodness.NormalizedBlowupListedPieceOfTsharp

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def NormalizedBlowupIsListedPiece (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) :
    Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (c : IdealSheaf k K),
    ff.residualLocus.Nonempty → IsListedPiece ff V La → IsCoherentIdeal V c → IsCosupportedIn V c (pullback ff.model ff.β) →
    InvariantIdeals.IsInvariantIdeal K F (pullback X π) V c →
    IsListedPiece ff (normalizedBlowup V c) (La.pullback V) ∧
    {R | R ∈ normalizedBlowup V c ∧ ¬ ff.IsOverResidualLocus R} = {R | R ∈ V ∧ ¬ ff.IsOverResidualLocus R} ∧
    tube ff.model ff.β (normalizedBlowup V c) = tube ff.model ff.β V

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem normalizedBlowupIsListedPiece_of_goodStar_kummerData (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) (hg0 : GoodStarLocal K F X π) (hg1 : GoodStarFinerCover K F X π)
    (hg2 : GoodStarEtaleDescent K F X π) (hKD : TrivializedAffineKummerData K F X π) : NormalizedBlowupIsListedPiece K F X π := by
  intro hS ff V La c hBne hP hc hcos hinv
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hβ : IsCoherentIdeal ff.model ff.β := FieldCriterion.frameReducedIdealIsIdeal_holds k E K F X π hS ff
  obtain ⟨W', hW'⟩ := hP.1.1
  obtain ⟨hBM, hVo, hVξ⟩ := hW'.1 hBne
  obtain ⟨⟨⟨W'', hW'', hopen''⟩, hiff, htube, -⟩, -⟩ :=
    FoliationFreePatching.normalizedBlowupStaysOpenInModel k K ff.model ff.β ff.isNormalVariety hβ W' V hBM hVo c hc hcos
  have hoff : ∀ R, (R ∈ normalizedBlowup V c ∧ ¬ ff.IsOverResidualLocus R) ↔ (R ∈ V ∧ ¬ ff.IsOverResidualLocus R) := by
    intro R
    have := hiff R
    simp only [FrameData.IsOverResidualLocus, not_not]
    exact this
  have hOT : ff.IsFrameOpen (normalizedBlowup V c) := by
    refine ⟨W'', fun _ ↦ ⟨hW'', hopen'', fun R hR hnot ↦ hVξ R ((hoff R).1 ⟨hR, hnot⟩).1 hnot⟩, fun hB0 ↦ ?_⟩
    exact absurd hB0 hBne.ne_empty
  have hdom : ∀ R' ∈ normalizedBlowup V c, ∃ R ∈ V, Dominates R' R := by
    rintro R' ⟨R, hR, -, -, -, -, -, -, hd⟩
    exact ⟨R, hR, hd⟩
  have hL' := (frameList_pullback K F X π hS ff V (normalizedBlowup V c) La hP.1 hOT hdom).1
  refine ⟨(isListedPiece_of_goodStar_cover K F X π hg0 hKD (goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData hg1 hg2 hKD) hS ff (normalizedBlowup V c) (La.pullback V) hL'
    (normalizedBlowup_exists_goodStar_kummerChart hP1 hg0 hKD hS ff hP hc hinv hOT hdom)), ?_, htube⟩
  ext R
  exact hoff R

theorem normalizedBlowupIsListedPiece_of_normalizedBlowupOfListedPiece (h : NormalizedBlowupOfListedPiece K F X π) : NormalizedBlowupIsListedPiece K F X π :=
  fun hS ff V La c hB hP hc hcos hinv ↦
    ⟨(h hS ff V La c hB hP hc hcos hinv).1, (h hS ff V La c hB hP hc hcos hinv).2.1,
      (h hS ff V La c hB hP hc hcos hinv).2.2.1⟩

end Foliation.AllRanks.Global.LocalGoodness
