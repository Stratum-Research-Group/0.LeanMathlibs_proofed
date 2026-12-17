import Foliation.AllRanks.Global.ListedStructures.GluingStatements
import Foliation.AllRanks.Global.FieldCriterion.Statements
import Foliation.AllRanks.Global.FoliationFreePatching.PatchingLemmas
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Curves.GlobalStep.ChartsAndPositiveParts

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Classical

universe u

section gen
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_eq_spanIn_one_of_between {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) (hRS : (R : Set K) ⊆ S) :
    spanIn R S = spanIn R {1} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨x, hS hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span (hRS R.one_mem)

end gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def InterpolationIdealInvertible : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (ψ : AnalyticFrameLocus ff.model ff.β → ℝ) (q : ℚ)
    (p p' p1 p1' : IdealQuotientPresentation k K) (aa : IdealSheaf k K) (C : ℕ),
    ff.residualLocus.Nonempty → IsListedPiece ff V La →
    p'.N = p.N → SeesPresentationStrongly ff.model ff.β V p p' → p.toFun ff.model ff.β = (fun w => ψ w - q) →
    p1'.N = p1.N → SeesPresentationStrongly ff.model ff.β V p1 p1' → p1.toFun ff.model ff.β = (fun w => ψ w - (q + 1 : ℚ)) →
    IsCoherentIdeal V aa → IsCosupportedIn V aa (pullback ff.model ff.β) →
    0 < C → p.N ∣ C → (∀ w ∈ tube ff.model ff.β V, negLogIdealNorm V aa w.pt ≤ C) →
    ∀ (Sg : Model k K) (Lp : DivisorList k K), kummerResolutionRel K F X π ff V La (addIdeal aa (cutOffIdealPos ff.model p p' C)) Sg Lp →
      ∀ R ∈ preimageModel Sg (effectiveLocus ff.model p1 V), IsPrincipalAt (pullback V aa) R

theorem resolutionInterpolation_kummerResolutionRel_of_frameReducedIdealIsIdeal_interpolationIdealInvertible (hβI : FrameReducedIdealIsIdeal.{u}) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (h7 : InterpolationIdealInvertible K F X π) :
    ResolutionInterpolation K F X π (kummerResolutionRel K F X π) := by
  intro hS ff V La ψ q p p' p1 p1' aa C hB hLP hpN hss hpfn hp1N hss1 hp1fn hIaa hCaa hC hCd hCge Sg Lp hres
  have h7' := h7 hS ff V La ψ q p p' p1 p1' aa C hB hLP hpN hss hpfn hp1N hss1 hp1fn hIaa hCaa hC hCd hCge Sg Lp hres
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  obtain ⟨W', hW'⟩ := hLP.1.1
  obtain ⟨hW'B, hVo, -⟩ := hW'.1 hB
  obtain ⟨hW'v, -⟩ := Seeing.isFrameBlowupModel_isVariety_modif hW hW'B
  obtain ⟨-, hD4⟩ := cutOffIdealsExist k K ff.model ff.β hW hβ W' V hW'B hVo ψ q p p' hpN hss hpfn
  obtain ⟨⟨hbI, -, -⟩, -, -, hbO, -⟩ := hD4 C hC hCd
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, hVo.2⟩
  have hIa := ((ChartProperties.idealSheafAxioms k).ops hIaa hbI).2.1
  have hCa := ((ChartProperties.idealSheafAxioms k).ops_cos hVV hIaa hbI hCaa).2.1
  have hres' : FieldCriterion.IsResolutionAlongIdeal K F X π ff V La (addIdeal aa (cutOffIdealPos ff.model p p' C)) Sg Lp := hres
  obtain ⟨-, hL4b⟩ := hL4 hS ff V La _ hLP hIa hCa
  obtain ⟨-, hproj, htube, -, hiso, hLPs, -, hzero⟩ := hL4b Sg Lp hres'
  have hunit : ∀ R ∈ effectiveLocus ff.model p.neg V,
      ∃ g : K, g ≠ 0 ∧ addIdeal aa (cutOffIdealPos ff.model p p' C) R = spanIn R {g} := by
    intro R hR
    refine ⟨1, one_ne_zero, ?_⟩
    have haR : aa R ⊆ R := ((ChartProperties.idealSheafAxioms k).at_pt hVV hIaa hR.1).1
    show spanIn R (aa R ∪ cutOffIdealPos ff.model p p' C R) = spanIn R {1}
    rw [hbO R hR]
    exact spanIn_eq_spanIn_one_of_between (Set.union_subset haR subset_rfl) Set.subset_union_right
  have h4 : preimageModel Sg (effectiveLocus ff.model p.neg V) = effectiveLocus ff.model p.neg V := by
    ext R
    constructor
    · rintro ⟨hR, R₀, hR₀, hd⟩
      have := (hiso R₀ hR₀.1 (hunit R₀ hR₀)).2 R hR hd
      subst this
      exact hR₀
    · intro hR
      exact ⟨(hiso R hR.1 (hunit R hR)).1, R, hR, ⟨le_rfl, subset_rfl⟩⟩

  obtain ⟨CS, S, -, -, -, -, hLp⟩ := hres'
  subst hLp
  have hpp : ∀ R ∈ effectiveLocus ff.model p.neg V, ∀ J : IdealSheaf k K,
      pullback (normalizedBlowup V (addIdeal aa (cutOffIdealPos ff.model p p' C))) (pullback V J) R = pullback V J R := by
    intro R hR J
    have hVv : IsNormalVariety V := GluingBlowupData.isVariety_of_isOpenIn hW'v hVo ⟨R, hR.1⟩
    have hnb := (ChartProperties.normalizedBlowupChartDescription k).var hVv hIa
    have hRn : R ∈ normalizedBlowup V (addIdeal aa (cutOffIdealPos ff.model p p' C)) := by
      rw [(ChartProperties.normalizedBlowupChartDescription k).of_princ hVv hIa hR.1]
      obtain ⟨g, -, hg⟩ := hunit R hR
      exact ⟨g, hg⟩
    exact (ChartProperties.idealSheafAxioms k).pull_pull hVv hnb.1 hnb.2.1.1 (Seeing.isLocalSubalgebra_of_mem_isVariety hVv hR.1) ⟨R, hRn, ⟨le_rfl, subset_rfl⟩⟩
  have hD : ∀ a : Fin La.length,
      (FieldCriterion.resolvedList V La DivisorList.empty (addIdeal aa (cutOffIdealPos ff.model p p' C)) S).divisor (Fin.castAdd S.length (Fin.castAdd DivisorList.empty.length a)) =
        pullback (normalizedBlowup V (addIdeal aa (cutOffIdealPos ff.model p p' C))) (pullback V (La.divisor a)) := by
    intro a
    exact (Fin.append_left _ (FieldCriterion.exceptionalList S).divisor (Fin.castAdd DivisorList.empty.length a)).trans
      (congrArg (pullback (normalizedBlowup V (addIdeal aa (cutOffIdealPos ff.model p p' C))))
        (Fin.append_left (fun a => pullback V (La.divisor a)) DivisorList.empty.divisor a))
  have hE : ∀ a : Fin La.length,
      (FieldCriterion.resolvedList V La DivisorList.empty (addIdeal aa (cutOffIdealPos ff.model p p' C)) S).order (Fin.castAdd S.length (Fin.castAdd DivisorList.empty.length a)) =
        La.order a := by
    intro a
    exact (Fin.append_left _ (FieldCriterion.exceptionalList S).order (Fin.castAdd DivisorList.empty.length a)).trans
      (Fin.append_left La.order DivisorList.empty.order a)
  refine ⟨hLPs, hproj, htube, h4, ?_, ?_, h7'⟩
  · rintro ⟨bv, hbv⟩ R hR
    by_cases h : bv < La.length
    · right
      exact ⟨⟨bv, h⟩, (congrFun (hD ⟨bv, h⟩) R).trans (hpp R hR _), hE ⟨bv, h⟩⟩
    · left
      exact hzero ⟨bv, hbv⟩ (Nat.le_of_not_lt h) R (hiso R hR.1 (hunit R hR)).1 ⟨R, hR.1, hunit R hR, ⟨le_rfl, subset_rfl⟩⟩
  · intro a
    exact ⟨Fin.castAdd S.length (Fin.castAdd DivisorList.empty.length a), hE a, fun R hR => (congrFun (hD a) R).trans (hpp R hR _)⟩

end Foliation.AllRanks.Global.ListedStructures
