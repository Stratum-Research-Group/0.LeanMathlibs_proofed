import Foliation.AllRanks.Global.LocalGoodness.TsharpLocalToGlobal
import Foliation.AllRanks.Global.FoliationFreePatching.PatchingLemmas
import Foliation.AllRanks.Global.FieldCriterion.FrameBetaIsIdeal

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def NormalizedBlowupKummerChartsGoodStar (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) :
    Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (c : IdealSheaf k K),
    ff.residualLocus.Nonempty → IsListedPiece ff V La → IsCoherentIdeal V c → IsCosupportedIn V c (pullback ff.model ff.β) →
    InvariantIdeals.IsInvariantIdeal K F (pullback X π) V c → IsFrameList ff (normalizedBlowup V c) (La.pullback V) →
    (∀ A' h', IsTrivializedAffine (normalizedBlowup V c) (La.pullback V) A' h' →
      InvariantIdeals.IsFoliationGoodProjective K F (frameKummerChart ff A' (La.pullback V) h') (piGens K X π A')) ∧
    ∀ (A : Subalgebra k K) (h : Fin La.length → K) (A' : Subalgebra k K), IsTrivializedAffine V La A h →
      IsAffineChart A' → spec A' ⊆ normalizedBlowup V c → A ≤ A' →
      InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A' (La.pullback V) h) (piGens K X π A') =
        InvariantIdeals.derivationSpan (frameKummerChart ff A' (La.pullback V) h : Set E)
          (InvariantIdeals.foliationLogDerivationExtensions K F (frameKummerChart ff A La h) (piGens K X π A))

theorem normalizedBlowupOfListedPiece_of_kummerChartsGoodStar (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (hch : NormalizedBlowupKummerChartsGoodStar K F X π) : NormalizedBlowupOfListedPiece K F X π := by
  intro hS ff V La c hBne hP hc hcos hinv
  have : CharZero k := hS.2.1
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
  obtain ⟨hgood, hT⟩ := hch hS ff V La c hBne hP hc hcos hinv hL'
  refine ⟨⟨hL', hgood⟩, ?_, htube, hT⟩
  ext R
  exact hoff R

end Foliation.AllRanks.Global.LocalGoodness
