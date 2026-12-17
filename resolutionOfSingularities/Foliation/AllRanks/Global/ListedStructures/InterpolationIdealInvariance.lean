import Foliation.AllRanks.Global.ListedStructures.InvariantInterpolationConditional
import Foliation.AllRanks.Global.InvariantIdeals.InvertibleIdealsInvariant
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealSumsProducts
import Foliation.AllRanks.Global.FieldCriterion.CosupportOverBInZ
import Foliation.AllRanks.Global.LocalGoodness.PreGoodOfListedPiece

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Classical

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem interpolationIdealInvariant_of (hβI : FrameReducedIdealIsIdeal.{u}) (hPG : ListedPieceIsPreGood K F X π)
    (h7b : InvariantIdeals.InvariantIdealSumMul.{u}) : InterpolationIdealInvariant K F X π := by
  intro hS ff V La ψ q p p' c C hB hLP hpN hss hpfn hIc hCc hInv hC hCd
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have : IsAlgClosed E := hS.2.2.1
  have hK : Algebra.IsAlgebraic K E := hS.2.2.2.1
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  rcases V.eq_empty_or_nonempty with h0 | hVne
  · subst h0
    exact ⟨fun R hR => by simp at hR, fun R hR => by simp at hR⟩
  obtain ⟨W', hW'⟩ := hLP.1.1
  obtain ⟨hW'B, hVo, -⟩ := hW'.1 hB
  obtain ⟨hW'v, hW'm⟩ := Seeing.isFrameBlowupModel_isVariety_modif hW hW'B
  have hVv : IsNormalVariety V := GluingBlowupData.isVariety_of_isOpenIn hW'v hVo hVne
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, hVo.2⟩
  obtain ⟨-, hD4⟩ := cutOffIdealsExist k K ff.model ff.β hW hβ W' V hW'B hVo ψ q p p' hpN hss hpfn
  obtain ⟨⟨hbI, hbC, hbP⟩, -⟩ := hD4 C hC hCd

  obtain ⟨J₀, hJ₀, -, hWJ, hWπ⟩ := ff.isNormalizedBlowupModel
  have hWX : LiesOver ff.model X := by
    rw [hWJ]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hX hJ₀).2.1.1
  have hVW : LiesOver V ff.model := fun R' hR' => hW'm.1 R' (hVo.1 hR')
  have hVX : LiesOver V X := Seeing.over_trans hVW hWX
  have hπV : IsCoherentIdeal V (pullback X π) := ((ChartProperties.idealSheafAxioms k).pull_idl hX hVV hVX hπ).1
  have hπP : ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ pullback X π R = spanIn R {g} := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hVW R hR
    obtain ⟨g, hg0, hg⟩ := hWπ R₀ hR₀
    have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hVv hR
    refine ⟨g, hg0, ?_⟩
    rw [← (ChartProperties.idealSheafAxioms k).pull_pull hX hW hWX hRl ⟨R₀, hR₀, hd⟩, (ChartProperties.idealSheafAxioms k).pull_at hW hR₀ hRl hd, hg,
      Seeing.spanIn_spanIn_of_le hd.1]
  have hset : InvariantIdeals.IsOpenInVarietyWithInvertibleBoundary K V (pullback X π) V := ⟨hVv, hπV, hπP, hVV⟩
  have hpre : InvariantIdeals.IsPreGood K F (pullback X π) V := hPG hS ff V La hLP

  have hbZ : IsCosupportedIn V (cutOffIdealPos ff.model p p' C) (pullback X π) :=
    FieldCriterion.cosuppInZOfCosuppOverBoundary K F X π hS ff V _ hLP.1.1 hbI hbC
  have hbinv : ∀ R ∈ V, ∃ g : K, g ≠ 0 ∧ cutOffIdealPos ff.model p p' C R = spanIn R {g} := by
    intro R hR
    obtain ⟨g, hg⟩ := (hbP R hR).1
    refine ⟨g, ?_, hg⟩
    rintro rfl
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := (ChartProperties.idealSheafAxioms k).at_pt hVV hbI hR
    have hf : f ∈ spanIn R {(0 : K)} := by
      rw [← hg, hT]; exact Submodule.subset_span hfT
    unfold spanIn at hf
    rw [Submodule.span_singleton_eq_bot.2 rfl] at hf
    exact hf0 hf
  have hbInv : InvariantIdeals.IsInvariantIdeal K F (pullback X π) V (cutOffIdealPos ff.model p p' C) :=
    InvariantIdeals.invertible_invariant k E K hK F V (pullback X π) V _ hset hpre hbI hbZ hbinv

  exact (h7b k E K hK F V (pullback X π) V c _ hset hpre hIc hbI hInv hbInv).1

theorem invariantInterpolation_of_betaIdeal_sumInvariant (hβI : FrameReducedIdealIsIdeal.{u}) (h3a : NormalizedBlowupOfListedPiece K F X π)
    (hPG : ListedPieceIsPreGood K F X π) (h7b : InvariantIdeals.InvariantIdealSumMul.{u}) : InvariantInterpolation K F X π :=
  invariantInterpolation_of_interpolationIdealInvariant K F X π hβI h3a (interpolationIdealInvariant_of K F X π hβI hPG h7b)

end Foliation.AllRanks.Global.ListedStructures
