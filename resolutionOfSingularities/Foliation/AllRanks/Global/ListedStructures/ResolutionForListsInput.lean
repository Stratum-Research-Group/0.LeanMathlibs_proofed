import Foliation.AllRanks.Global.ListedStructures.PushforwardIdealIsCoherent
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceRestriction
import Foliation.AllRanks.Global.LocalGoodness.ListPullback
import Foliation.Curves.GlobalStep.PrincipalPullbackLemmas

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section res
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isCoherentIdeal_idealListProd {W : Model k K} (h1 : IsCoherentIdeal W oneIdeal) :
    ∀ (l : List (IdealSheaf k K)), (∀ I ∈ l, IsCoherentIdeal W I) → IsCoherentIdeal W (idealListProd l)
  | [], _ => h1
  | I :: l, h => ((ChartProperties.idealSheafAxioms k).ops (h I (List.mem_cons.2 (Or.inl rfl)))
      (isCoherentIdeal_idealListProd h1 l (fun J hJ => h J (List.mem_cons.2 (Or.inr hJ))))).1

theorem isCosupportedIn_idealListProd {W : Model k K} (hWo : IsOpenSubspace W W) {π : IdealSheaf k K} (h1 : IsCoherentIdeal W oneIdeal) (h1c : IsCosupportedIn W oneIdeal π) :
    ∀ (l : List (IdealSheaf k K)), (∀ I ∈ l, IsCoherentIdeal W I ∧ IsCosupportedIn W I π) → IsCosupportedIn W (idealListProd l) π
  | [], _ => h1c
  | I :: l, h =>
    ((ChartProperties.idealSheafAxioms k).ops_cos hWo (h I (List.mem_cons.2 (Or.inl rfl))).1
      (isCoherentIdeal_idealListProd h1 l (fun J hJ => (h J (List.mem_cons.2 (Or.inr hJ))).1))
      (h I (List.mem_cons.2 (Or.inl rfl))).2).1
      (isCosupportedIn_idealListProd hWo h1 h1c l (fun J hJ => h J (List.mem_cons.2 (Or.inr hJ))))

theorem isCosupportedIn_oneIdeal_pull {W V : Model k K} (hW : IsNormalVariety W) (hV : IsNormalVariety V) (hO : LiesOver V W) {β : IdealSheaf k K}
    (hβ : IsCoherentIdeal W β) : IsCosupportedIn V oneIdeal (pullback W β) := by
  intro R hR f hf
  obtain ⟨R₀, hR₀, hd⟩ := hO R hR
  have hfR : f ∈ (R : Set K) := pull_subset_of_dominates' hW hβ hR₀ (Seeing.isLocalSubalgebra_of_mem_isVariety hV hR) hd hf
  refine ⟨hfR, 1, ?_⟩
  rw [pow_one]; show f ∈ (Submodule.span R (R : Set K) : Set K); exact Submodule.subset_span hfR

end res

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem isFrameList_concat {ff : FrameData K F X π} {V : Model k K} {La La' : DivisorList k K} (h : IsFrameList ff V La)
    (h' : IsFrameList ff V La') : IsFrameList ff V (DivisorList.concat La La') := by
  refine ⟨h.1, fun a => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp only [DivisorList.concat, Fin.append_left]; exact h.2 i
  · simp only [DivisorList.concat, Fin.append_right]; exact h'.2 j

theorem blowupChoice_cutIdeals_isCoherentIdeal_isCosupportedIn (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (S : BlowupChoice RC ff) :
    IsCoherentIdeal S.second.first.upperRegion (cutIdealAtNine S.second S.cutConstantNine) ∧ IsCosupportedIn S.second.first.upperRegion (cutIdealAtNine S.second S.cutConstantNine) (pullback ff.model ff.β) ∧
    (∀ R ∈ effectiveLocus ff.model (S.second.first.pψ 9) S.second.first.upperRegion, cutIdealAtNine S.second S.cutConstantNine R = (R : Set K)) ∧
    IsCoherentIdeal S.second.first.upperRegion S.tauIdeal ∧ IsCosupportedIn S.second.first.upperRegion S.tauIdeal (pullback ff.model ff.β) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨hBne, hW₁, hO₁, hV₁W, hBM⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS S.second.first
  have oY := firstGluingStage_isOpenIn_upperRegion_nbl K F X π h9 hS S.second.first
  have hc := S.blowupIdeal_spec

  have hss9 := seesPresentationStrongly_mono (S.second.first.seeψ₁ 9 nine_mem_thresholdLevels) (fun R (h : R ∈ S.second.first.upperRegion) => h.1.1)
  have hD4 := (cutOffIdealsExist k K ff.model ff.β hW hβ' (normalizedBlowup ff.model S.second.first.ideal₁) S.second.first.upperRegion hBM oY S.second.first.ψ 9
    (S.second.first.pψ 9) (S.second.first.pψm 9) (S.second.first.ψ_N 9 nine_mem_thresholdLevels) hss9 (S.second.first.ψ_fn 9 nine_mem_thresholdLevels)).2 S.cutConstantNine S.cutConstantNine_pos
    S.dvd_cutConstantNine
  have hbI : IsCoherentIdeal S.second.first.upperRegion (cutIdealAtNine S.second S.cutConstantNine) := hD4.2.1.1
  have hbC : IsCosupportedIn S.second.first.upperRegion (cutIdealAtNine S.second S.cutConstantNine) (pullback ff.model ff.β) := hD4.2.1.2.1
  have hτI : IsCoherentIdeal S.second.first.upperRegion S.tauIdeal := by
    have h1 : IsCoherentIdeal S.second.first.upperRegion oneIdeal := ((ChartProperties.idealSheafAxioms k).ops hc.1 hc.1).2.2.2.2
    refine ((ChartProperties.idealSheafAxioms k).ops ((ChartProperties.idealSheafAxioms k).ops hc.1 hbI).2.1 (isCoherentIdeal_idealListProd h1 _ ?_)).1
    intro I hI
    rw [List.mem_ofFn] at hI
    obtain ⟨l, rfl⟩ := hI
    exact ((ChartProperties.idealSheafAxioms k).ops (S.pushforwardIdealsGood_exponent l).1 (((ChartProperties.idealSheafAxioms k).ops hbI hbI).2.2.1 S.exponent)).2.1
  have hτC : IsCosupportedIn S.second.first.upperRegion S.tauIdeal (pullback ff.model ff.β) := by
    rcases S.second.first.upperRegion.eq_empty_or_nonempty with hE | hNe
    · intro R hR; exact absurd hR (by rw [hE]; exact Set.notMem_empty _)
    have hY₁v : IsNormalVariety S.second.first.upperRegion := isVarietyOfIsOpen k _ _ _ hW₁ oY hNe
    have hOY : LiesOver S.second.first.upperRegion ff.model := fun R hR => hO₁ R (oY.1 hR)
    have hYo := isOpenIn_self hY₁v
    have h1 : IsCoherentIdeal S.second.first.upperRegion oneIdeal := ((ChartProperties.idealSheafAxioms k).ops hc.1 hc.1).2.2.2.2
    have hpI : ∀ I ∈ List.ofFn (fun l => addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent)),
        IsCoherentIdeal S.second.first.upperRegion I ∧ IsCosupportedIn S.second.first.upperRegion I (pullback ff.model ff.β) := by
      intro I hI
      rw [List.mem_ofFn] at hI
      obtain ⟨l, rfl⟩ := hI
      have hbd : IsCoherentIdeal S.second.first.upperRegion (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent) := ((ChartProperties.idealSheafAxioms k).ops hbI hbI).2.2.1 S.exponent
      exact ⟨((ChartProperties.idealSheafAxioms k).ops (S.pushforwardIdealsGood_exponent l).1 hbd).2.1,
        ((ChartProperties.idealSheafAxioms k).ops_cos hYo (S.pushforwardIdealsGood_exponent l).1 hbd (S.pushforwardIdealsGood_exponent l).2.1).2.1⟩
    have hpC := isCosupportedIn_idealListProd hYo h1 (isCosupportedIn_oneIdeal_pull hW hY₁v hOY hβ') _ hpI
    have hcb : IsCosupportedIn S.second.first.upperRegion (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) (pullback ff.model ff.β) :=
      ((ChartProperties.idealSheafAxioms k).ops_cos hYo hc.1 hbI hc.2.1).2.1
    exact ((ChartProperties.idealSheafAxioms k).ops_cos hYo ((ChartProperties.idealSheafAxioms k).ops hc.1 hbI).2.1
      (isCoherentIdeal_idealListProd h1 _ (fun I hI => (hpI I hI).1)) hcb).1 hpC
  exact ⟨hbI, hbC, hD4.2.2.2.2, hτI, hτC⟩

theorem tauDataAdmissible_single_of_cartier_trivial (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (h11 : SecondStagePiecesListed K F X π RC) (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (S : BlowupChoice RC ff)
    (hL3ii : ∀ l, IsCartierOn S.tauBlowup (tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l) ∧ ∀ R ∈ S.tauBlowup, tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l R ⊆ (R : Set K))
    (hL3iv : (∀ R ∈ S.second.first.trivialLocus, S.tauIdeal R = (R : Set K)) ∧ preimageModel S.tauBlowup S.second.first.trivialLocus = S.second.first.trivialLocus ∧
      ∀ l, ∀ R ∈ S.second.first.trivialLocus, IsDivisorZeroAt (tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l) R) :
    IsListedPiece ff S.second.first.upperRegion S.second.first.list₁ ∧ IsCoherentIdeal S.second.first.upperRegion S.tauIdeal ∧ IsCosupportedIn S.second.first.upperRegion S.tauIdeal (pullback ff.model ff.β) ∧
    IsFrameList ff S.tauBlowup S.tauDivisorList ∧ DivisorList.IsEffective S.tauBlowup S.tauDivisorList ∧ IsFrameList ff S.tauBlowup S.tauList ∧
    (∀ R ∈ S.second.first.trivialLocus, S.tauIdeal R = (R : Set K)) ∧
    ∀ l, ∀ R ∈ preimageModel S.tauBlowup S.second.first.trivialLocus, IsDivisorZeroAt (S.tauDivisorList.divisor l) R := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨hBne, hW₁, hO₁, hV₁W, hBM⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS S.second.first
  have oY := firstGluingStage_isOpenIn_upperRegion_nbl K F X π h9 hS S.second.first
  have hD1 := upperRegionListed_of_offBBookkeeping_of_restrict K F X π hβ h9 (isListedPiece_restrict K F X π) hS ff S.second.first
  have hLP1 : IsListedPiece ff S.second.first.upperRegion S.second.first.list₁ := hD1.2.2.2.1
  have hE11 := (h11 hS ff S.second).2.2.2.2
  have he1 : ∀ l, 1 ≤ S.second.upperPreimageList.order l := fun l => (hE11.1.1.2 l).2.2
  obtain ⟨hbI, hbC, -, hτI, hτC⟩ := blowupChoice_cutIdeals_isCoherentIdeal_isCosupportedIn K F X π RC hβ h9 hS S
  have hc := S.blowupIdeal_spec

  obtain ⟨⟨W'', hW''B, hYτo⟩, hoff, -, -, -⟩ :=
    (normalizedBlowupStaysOpenInModel k K ff.model ff.β hW hβ' (normalizedBlowup ff.model S.second.first.ideal₁) S.second.first.upperRegion hBM oY S.tauIdeal hτI hτC).1
  have hYτT : ff.IsFrameOpen S.tauBlowup := by
    refine ⟨W'', fun _ => ⟨hW''B, hYτo, fun R hR hB => ?_⟩, fun hB0 => absurd hBne (by rw [hB0]; exact Set.not_nonempty_empty)⟩
    have h1 : (1 : K) ∈ pullback ff.model ff.β R := not_not.1 hB
    have hRY : R ∈ S.second.first.upperRegion := ((hoff R).1 ⟨hR, h1⟩).1
    obtain ⟨W₁', hW₁'⟩ := hLP1.1.1
    exact (hW₁'.1 hBne).2.2 R hRY hB

  have hoffτ : ∀ R ∈ S.tauBlowup, ¬ ff.IsOverResidualLocus R → R ∈ S.second.first.trivialLocus := fun R hR hB =>
    Or.inr ⟨((hoff R).1 ⟨hR, not_not.1 hB⟩).1, hB⟩
  have hMbL : IsFrameList ff S.tauBlowup S.tauDivisorList :=
    ⟨hYτT, fun l => ⟨(hL3ii l).1, fun R hR hB => hL3iv.2.2 l R (hoffτ R hR hB), he1 l⟩⟩
  have hLY := (frameList_pullback K F X π hS ff S.second.first.upperRegion S.tauBlowup S.second.first.list₁ hLP1.1 hYτT
    (fun R hR => by obtain ⟨R₀, hR₀, j, -, -, A, -, -, hd⟩ := hR; exact ⟨R₀, hR₀, hd⟩)).1
  refine ⟨hLP1, hτI, hτC, hMbL, fun l R hR => (hL3ii l).2 R hR, ?_, hL3iv.1, ?_⟩
  · exact isFrameList_concat K F X π hLY hMbL
  · intro l R hR
    rw [hL3iv.2.1] at hR
    exact hL3iv.2.2 l R hR

theorem tauDataAdmissible_of_tauBlowupCompatible (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (h11 : SecondStagePiecesListed K F X π RC) (hL3 : TauBlowupCompatible K F X π RC) : TauDataAdmissible K F X π RC := fun hS ff S =>
  tauDataAdmissible_single_of_cartier_trivial K F X π RC hβ h9 h11 hS S (hL3 hS ff S).1 (hL3 hS ff S).2.2.1

end Foliation.AllRanks.Global.ListedStructures
