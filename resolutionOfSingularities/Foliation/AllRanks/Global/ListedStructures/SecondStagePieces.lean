import Foliation.AllRanks.Global.ListedStructures.StagesAtChartResolution
import Foliation.AllRanks.Global.ListedStructures.LocalRingCoincidences

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem tube_preimageModel_eq_of_tube_subset {W : Model k K} {β : IdealSheaf k K} {Y V S : Model k K} (hV : IsNormalVariety V)
    (hO : LiesOver Y V) (hS : S ⊆ V) (hYS : tube W β S ⊆ tube W β Y) :
    tube W β (preimageModel Y S) = tube W β S := by
  ext w; constructor
  · rintro ⟨R, ⟨hR, R₀, hR₀, hd⟩, hc⟩; exact ⟨R₀, hR₀, Seeing.centre_of_dominates hc hd⟩
  · intro hw
    obtain ⟨R₀, hR₀, hc₀⟩ := hw
    obtain ⟨R, hR, hc⟩ := hYS ⟨R₀, hR₀, hc₀⟩
    obtain ⟨R₁, hR₁, hd⟩ := hO R hR
    have e : R₁ = R₀ := (ChartProperties.valuationPointAxioms k).cen_uniq hV hR₁ (hS hR₀) (Seeing.centre_of_dominates hc hd) hc₀
    subst e
    exact ⟨R, ⟨hR, R₁, hR₀, hd⟩, hc⟩

theorem tube_inter_eq {W : Model k K} {β : IdealSheaf k K} {V S T : Model k K} (hV : IsNormalVariety V) (hS : S ⊆ V)
    (hT : T ⊆ V) : tube W β (S ∩ T) = tube W β S ∩ tube W β T := by
  ext w; constructor
  · rintro ⟨R, hR, hc⟩; exact ⟨⟨R, hR.1, hc⟩, ⟨R, hR.2, hc⟩⟩
  · rintro ⟨⟨R, hR, hc⟩, ⟨R', hR', hc'⟩⟩
    have e : R = R' := (ChartProperties.valuationPointAxioms k).cen_uniq hV (hS hR) (hT hR') hc hc'
    subst e
    exact ⟨R, ⟨hR, hR'⟩, hc⟩

theorem not_overB_of_dominates_of_over {W W₁ : Model k K} (hW : IsNormalVariety W) {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β)
    (hO : LiesOver W₁ W) {R R₁ : Subalgebra k K} (hR₁ : R₁ ∈ W₁) (hRl : IsLocalSubalgebra R) (hd : Dominates R R₁)
    (h1 : (1 : K) ∈ pullback W β R) : (1 : K) ∈ pullback W β R₁ := by
  obtain ⟨R₀, hR₀, hd₀⟩ := hO R₁ hR₁
  have h := Seeing.one_mem_of_one_mem_pull hW hβ hR₀ hRl (Seeing.dominates_trans hd hd₀) h1
  exact Submodule.subset_span ⟨R₀, hR₀, hd₀, h⟩

theorem isOpenIn_of_nonempty_imp {Y U : Model k K} (hU : U ⊆ Y) (h : Y.Nonempty → IsOpenSubspace U Y) : IsOpenSubspace U Y := by
  rcases Y.eq_empty_or_nonempty with hY | hY
  · refine ⟨hU, fun R hR => ?_⟩
    have h' := hU hR
    rw [hY] at h'
    exact absurd h' (Set.notMem_empty R)
  · exact h hY

end gen

section Main
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem secondStagePiecesListed_upper_of_lower (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (hPG : ListedPieceIsPreGood K F X π) (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (G : SecondGluingStage RC ff)
    (h13 : (IsListedPiece ff G.resolvedPiece G.resolvedList ∧ DivisorList.IsEffective G.resolvedPiece G.resolvedList ∧
      (∃ c : IdealSheaf k K, IsCoherentIdeal G.first.enlargedV₀ c ∧ IsCosupportedIn G.first.enlargedV₀ c (pullback ff.model ff.β) ∧ G.resolvedPiece = normalizedBlowup G.first.enlargedV₀ c) ∧
      tube ff.model ff.β G.resolvedPiece = tube ff.model ff.β G.first.enlargedV₀) ∧
    preimageModel G.resolvedPiece (effectiveLocus ff.model (G.first.pψ 2).neg G.first.enlargedV₀) = effectiveLocus ff.model (G.first.pψ 2).neg G.first.enlargedV₀ ∧
    (∀ R ∈ preimageModel G.resolvedPiece (effectiveLocus ff.model (G.first.pψ 3) G.first.enlargedV₀), IsPrincipalAt (pullback ff.model G.first.ideal₁) R)) :
    (IsPreGoodPiece ff G.upperPreimage ∧ tube ff.model ff.β G.upperPreimage = {w | 0 ≤ G.first.χ w ∧ 3 ≤ G.first.ψ w} ∧
      ∀ R ∈ G.upperPreimage, ∃ R₁ ∈ G.first.overBOrCommon₁, Dominates R R₁) ∧
    (IsListedPiece ff G.upperPreimage G.upperPreimageList ∧ DivisorList.IsEffective G.upperPreimage G.upperPreimageList ∧
      IsListedPiece ff G.upperPreimageAboveFive G.upperPreimageList ∧ DivisorList.IsEffective G.upperPreimageAboveFive G.upperPreimageList ∧
      IsListedPiece ff G.middlePreimage G.upperPreimageList ∧ DivisorList.IsEffective G.middlePreimage G.upperPreimageList ∧
      tube ff.model ff.β G.upperPreimageAboveFive = {w | 0 ≤ G.first.χ w ∧ 5 ≤ G.first.ψ w} ∧
      ∀ R ∈ G.upperPreimageAboveFive, ∃ R₁ ∈ G.first.upperRegion, Dominates R R₁) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨⟨hLP, hEff, ⟨c0, hc0I, hc0C, hSig⟩, hTube⟩, -, hpr⟩ := h13
  obtain ⟨hJ₀, ⟨hBne, hBM₀, hOT₀, -, -⟩, -⟩ := G.first.listedStructure₀
  obtain ⟨hJ₁, ⟨-, hBM₁, hOT₁, -, -⟩, -⟩ := G.first.listedStructure₁
  have hvar₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1
  have hW₀ : IsNormalVariety (normalizedBlowup ff.model G.first.ideal₀) := hvar₀.1
  have hO₀ : LiesOver (normalizedBlowup ff.model G.first.ideal₀) ff.model := hvar₀.2.1.1
  have hV₀W : IsOpenSubspace G.first.V₀ (normalizedBlowup ff.model G.first.ideal₀) := (hOT₀.1 hBne).2.1
  have hvar₁ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ₁.1
  have hW₁ : IsNormalVariety (normalizedBlowup ff.model G.first.ideal₁) := hvar₁.1
  have hO₁ : LiesOver (normalizedBlowup ff.model G.first.ideal₁) ff.model := hvar₁.2.1.1
  have hV₁W : IsOpenSubspace G.first.V₁ (normalizedBlowup ff.model G.first.ideal₁) := (hOT₁.1 hBne).2.1
  have oχ : IsOpenSubspace G.first.chiNonneg₀ (normalizedBlowup ff.model G.first.ideal₀) := GluingBlowupData.isOpenIn_posPart hW hW₀ hO₀ hV₀W G.first.seeχ₀.1
  have o2 : IsOpenSubspace (G.first.psiLe₀ 2) (normalizedBlowup ff.model G.first.ideal₀) :=
    GluingBlowupData.isOpenIn_posPart hW hW₀ hO₀ hV₀W (GluingDivisorData.sees_neg (G.first.seeψ₀ 2 two_mem_thresholdLevels).1)
  have o' : IsOpenSubspace G.first.enlargedV₀ (normalizedBlowup ff.model G.first.ideal₀) := isOpenIn_union oχ o2
  obtain ⟨oc₀, -, hoff₀, hoff₁, -, -, tc₀, tc₁⟩ := h9 hS ff G.first
  have oc : IsOpenSubspace G.first.overBOrCommon₀ (normalizedBlowup ff.model G.first.ideal₀) := ⟨oc₀.1.trans oχ.1, oc₀.2⟩
  have o3 : IsOpenSubspace (G.first.psiGe₀ 3) (normalizedBlowup ff.model G.first.ideal₀) :=
    GluingBlowupData.isOpenIn_posPart hW hW₀ hO₀ hV₀W (G.first.seeψ₀ 3 three_mem_thresholdLevels).1
  have oS : IsOpenSubspace (G.first.overBOrCommon₀ ∩ G.first.psiGe₀ 3) (normalizedBlowup ff.model G.first.ideal₀) := (ChartProperties.normalVarietyProperties k).inter oc o3
  have hSV' : G.first.overBOrCommon₀ ∩ G.first.psiGe₀ 3 ⊆ G.first.enlargedV₀ := fun R h => Or.inl h.1.1
  have hSV₀ : G.first.overBOrCommon₀ ∩ G.first.psiGe₀ 3 ⊆ G.first.V₀ := fun R h => h.2.1
  have hsub : G.first.enlargedV₀ ⊆ G.first.V₀ := Set.union_subset (fun R h => h.1) (fun R h => h.1)

  have hSigO₀ : LiesOver G.resolvedPiece (normalizedBlowup ff.model G.first.ideal₀) := fun R hR => by
    rw [hSig] at hR
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_mem_nbl hR
    exact ⟨R₀, o'.1 hR₀, hd⟩
  obtain ⟨W5, hW5⟩ := hLP.1.1
  obtain ⟨hBM5, hSig5, -⟩ := hW5.1 hBne
  obtain ⟨J5, hJ5, hW5e⟩ := hBM5
  subst hW5e
  have hvar5 := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ5.1
  have hWf : IsNormalVariety (normalizedBlowup ff.model J5) := hvar5.1
  have hO5 : LiesOver (normalizedBlowup ff.model J5) ff.model := hvar5.2.1.1
  have hSigOW : LiesOver G.resolvedPiece ff.model := fun R hR => hO5 R (hSig5.1 hR)
  have hSigLoc : ∀ R ∈ G.resolvedPiece, IsLocalSubalgebra R := fun R hR => Seeing.isLocalSubalgebra_of_mem_isVariety hWf (hSig5.1 hR)
  have hSigVar : G.resolvedPiece.Nonempty → IsNormalVariety G.resolvedPiece := fun hne =>
    isVarietyOfIsOpen k _ _ _ hWf hSig5 hne

  have hYYsub : G.upperPreimage ⊆ G.resolvedPiece := fun R h => h.1
  have oYY : IsOpenSubspace G.upperPreimage G.resolvedPiece := isOpenIn_of_nonempty_imp hYYsub fun hne =>
    ((ChartProperties.normalVarietyProperties k).preim (hSigVar hne) hW₀ hSigO₀ oS).1
  have oYY5 : IsOpenSubspace G.upperPreimage (normalizedBlowup ff.model J5) := isOpenIn_trans' oYY hSig5
  have hLYY : IsListedPiece ff G.upperPreimage G.upperPreimageList := isListedPiece_restrict K F X π hS ff _ _ _ hLP oYY
  have hYY3 : ∀ R ∈ G.upperPreimage, R ∈ preimageModel G.resolvedPiece (effectiveLocus ff.model (G.first.pψ 3) G.first.enlargedV₀) := by
    rintro R ⟨hR, R₀, hR₀, hd⟩
    refine ⟨hR, R₀, ?_, hd⟩
    rw [posPart_inter (W := ff.model) (G.first.pψ 3) hsub]
    exact ⟨hSV' hR₀, hR₀.2⟩

  have tS : tube ff.model ff.β (G.first.overBOrCommon₀ ∩ G.first.psiGe₀ 3) = {w | 0 ≤ G.first.χ w ∧ 3 ≤ G.first.ψ w} := by
    rw [tube_inter_eq hW₀ oc.1 o3.1, tc₀]
    have t7 := (strongSeeingSplits k K ff.model ff.β hW hβ' _ G.first.V₀ hBM₀ hV₀W (G.first.pψ 3) (G.first.pψm 3)
      (G.first.seeψ₀ 3 three_mem_thresholdLevels)).2.2
    show {w | 0 ≤ G.first.χ w} ∩ tube ff.model ff.β (effectiveLocus ff.model (G.first.pψ 3) G.first.V₀) = _
    rw [t7, G.first.ψ_fn 3 three_mem_thresholdLevels]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, -, h2⟩; refine ⟨h1, ?_⟩; push_cast at h2; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h1, interior_subset (G.first.χ_sub h1).1, ?_⟩
      push_cast; linarith
  have tYY : tube ff.model ff.β G.upperPreimage = {w | 0 ≤ G.first.χ w ∧ 3 ≤ G.first.ψ w} := by
    have e := tube_preimageModel_eq_of_tube_subset (W := ff.model) (β := ff.β) hW₀ hSigO₀ (fun R h => o'.1 (hSV' h)) (by
      rintro w ⟨R, hR, hc⟩
      rw [hTube]; exact ⟨R, hSV' hR, hc⟩)
    exact e.trans tS

  have hV₁c : G.first.overBOrCommon₁ ⊆ normalizedBlowup ff.model G.first.ideal₁ := fun R h => hV₁W.1 h.1.1
  have hmor : ∀ R ∈ G.upperPreimage, ∃ R₁ ∈ G.first.overBOrCommon₁, Dominates R R₁ := by
    intro R hR
    have hR5 : R ∈ normalizedBlowup ff.model J5 := hSig5.1 hR.1
    have hRl : IsLocalSubalgebra R := hSigLoc R hR.1
    by_cases hB : ff.IsOverResidualLocus R
    · obtain ⟨w, hc, -⟩ := FrameOfVariety.exists_isDivisorialPoint_centre hW hβ' (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ' ⟨J5, hJ5, rfl⟩) hR5 hB
      have hwY : w ∈ tube ff.model ff.β G.upperPreimage := ⟨R, hR, hc⟩
      rw [tYY] at hwY
      have hwc : w ∈ tube ff.model ff.β G.first.overBOrCommon₁ := by rw [tc₁]; exact hwY.1
      obtain ⟨R₁', hR₁', hc₁'⟩ := hwc
      obtain ⟨g, hg⟩ := hpr R (hYY3 R hR)
      obtain ⟨R₀, hR₀, hd₀⟩ := hO5 R hR5
      have hpa := (ChartProperties.idealSheafAxioms k).pull_at (J := G.first.ideal₁) hW hR₀ hRl hd₀
      have hN : IsNormal R := ((ChartProperties.subalgebraSpectrumProperties k).pt (Seeing.isPoint_of_mem_isVariety hWf hR5)).2.1
      obtain ⟨R₁, hR₁, hd₁⟩ := (ChartProperties.normalizedBlowupChartDescription k).up hW hJ₁.1 hR₀ hRl hN hd₀ ⟨g, by rw [← hpa]; exact hg⟩
      have e : R₁ = R₁' := (ChartProperties.valuationPointAxioms k).cen_uniq hW₁ hR₁ (hV₁c hR₁') (Seeing.centre_of_dominates hc hd₁) hc₁'
      subst e
      exact ⟨R₁, hR₁', hd₁⟩
    · have h1 : (1 : K) ∈ pullback ff.model ff.β R := by
        by_contra h; exact hB h
      obtain ⟨hRS, R₀, hR₀, hd⟩ := hR
      have hRV' : R ∈ G.first.enlargedV₀ := by
        have hiff := (normalizedBlowupStaysOpenInModel k K ff.model ff.β hW hβ' _ G.first.enlargedV₀ hBM₀ o' c0 hc0I hc0C).1.2.1 R
        rw [← hSig] at hiff
        exact (hiff.1 ⟨hRS, h1⟩).1
      have e : R = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hW₀ (o'.1 hRV') (o'.1 (hSV' hR₀)) hRl (Seeing.dominates_refl R) hd
      subst e
      have hm : R ∈ {R | R ∈ G.first.overBOrCommon₀ ∧ ¬ ff.IsOverResidualLocus R} := ⟨hR₀.1, hB⟩
      rw [hoff₀, ← hoff₁] at hm
      exact ⟨R, hm.1, Seeing.dominates_refl R⟩

  have hYYdom : ∀ R' ∈ G.upperPreimage, IsLocalSubalgebra R' ∧ ∃ R ∈ G.first.V₀, Dominates R' R := fun R' h =>
    ⟨hSigLoc R' h.1, by obtain ⟨R₀, hR₀, hd⟩ := h.2; exact ⟨R₀, hSV₀ hR₀, hd⟩⟩
  have hssYY : ∀ q ∈ thresholdLevels, SeesPresentationStrongly ff.model ff.β G.upperPreimage (G.first.pψ q) (G.first.pψm q) := fun q hq =>
    seesPresentationStrongly_of_forall_dominates hW hW₀ hO₀ hV₀W.1 (G.first.seeψ₀ q hq) hYYdom
  have hYY1sub : G.upperPreimageAboveFive ⊆ G.upperPreimage := fun R h => h.1
  have oYY1 : IsOpenSubspace G.upperPreimageAboveFive G.resolvedPiece := isOpenIn_of_nonempty_imp (fun R h => hYYsub h.1) fun hne =>
    GluingBlowupData.isOpenIn_posPart hW (hSigVar hne) hSigOW oYY (hssYY 5 five_mem_thresholdLevels).1
  have oYY8 : IsOpenSubspace G.middlePreimage G.resolvedPiece := isOpenIn_of_nonempty_imp (fun R h => hYYsub (hYY1sub h.1)) fun hne =>
    GluingBlowupData.isOpenIn_posPart hW (hSigVar hne) hSigOW oYY1
      (GluingDivisorData.sees_neg (sees_mono (hssYY 8 eight_mem_thresholdLevels).1 hYY1sub))
  have hL1 : IsListedPiece ff G.upperPreimageAboveFive G.upperPreimageList := isListedPiece_restrict K F X π hS ff _ _ _ hLP oYY1
  have hL8 : IsListedPiece ff G.middlePreimage G.upperPreimageList := isListedPiece_restrict K F X π hS ff _ _ _ hLP oYY8
  have tYY1 : tube ff.model ff.β G.upperPreimageAboveFive = {w | 0 ≤ G.first.χ w ∧ 5 ≤ G.first.ψ w} := by
    have t7 := (strongSeeingSplits k K ff.model ff.β hW hβ' _ G.upperPreimage ⟨J5, hJ5, rfl⟩ oYY5 (G.first.pψ 5) (G.first.pψm 5)
      (hssYY 5 five_mem_thresholdLevels)).2.2
    show tube ff.model ff.β (effectiveLocus ff.model (G.first.pψ 5) G.upperPreimage) = _
    rw [t7, tYY, G.first.ψ_fn 5 five_mem_thresholdLevels]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; refine ⟨h1, ?_⟩; push_cast at h2; linarith
    · rintro ⟨h1, h2⟩; refine ⟨⟨h1, by linarith⟩, ?_⟩; push_cast; linarith
  have hY1 : ∀ R ∈ G.upperPreimageAboveFive, ∃ R₁ ∈ G.first.upperRegion, Dominates R R₁ := by
    intro R hR
    obtain ⟨R₁, hR₁, hd⟩ := hmor R hR.1
    have hR₁V : R₁ ∈ G.first.V₁ := hR₁.1.1
    have hRS : R ∈ G.resolvedPiece := hYYsub hR.1
    have h5 : R₁ ∈ G.first.psiGe₁ 5 := by
      by_cases hB : ff.IsOverResidualLocus R
      · obtain ⟨w, hc, -⟩ := FrameOfVariety.exists_isDivisorialPoint_centre hW hβ' (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ' ⟨J5, hJ5, rfl⟩) (hSig5.1 hRS) hB
        have hw : w ∈ tube ff.model ff.β G.upperPreimageAboveFive := ⟨R, hR, hc⟩
        rw [tYY1] at hw
        refine centre_mem_posPart hW hβ' hBM₁ hV₁W (G.first.seeψ₁ 5 five_mem_thresholdLevels) hR₁V
          (Seeing.centre_of_dominates hc hd) ?_
        rw [G.first.ψ_fn 5 five_mem_thresholdLevels]
        show (0 : ℝ) ≤ G.first.ψ w - ((5 : ℚ) : ℝ)
        push_cast; linarith [hw.2]
      · have h1 : (1 : K) ∈ pullback ff.model ff.β R := by
          by_contra h; exact hB h
        have h1' := not_overB_of_dominates_of_over hW hβ' hO₁ (hV₁W.1 hR₁V) (hSigLoc R hRS) hd h1
        exact mem_posPart_of_one_mem_pull hW hW₁ hO₁ hV₁W.1 hβ' (G.first.seeψ₁ 5 five_mem_thresholdLevels).1 hR₁V h1'
    exact ⟨R₁, ⟨hR₁.1, h5, hR₁⟩, hd⟩
  exact ⟨⟨⟨hLYY.1.1, hPG hS ff _ _ hLYY⟩, tYY, hmor⟩,
    ⟨hLYY, fun a R hR => hEff a R (hYYsub hR), hL1, fun a R hR => hEff a R (hYYsub (hYY1sub hR)), hL8,
     fun a R hR => hEff a R (hYYsub (hYY1sub hR.1)), tYY1, hY1⟩⟩

theorem secondStagePiecesListed_of (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (hPG : ListedPieceIsPreGood K F X π) (h6a : ResolutionInterpolation K F X π RC)
    (hEff : FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (aa : IdealSheaf k K)
      (Y : Model k K) (La' : DivisorList k K), IsListedPiece ff V La → IsCoherentIdeal V aa → IsCosupportedIn V aa (pullback ff.model ff.β) →
      RC ff V La aa Y La' → La.IsEffective V → La'.IsEffective Y) :
    SecondStagePiecesListed K F X π RC := by
  intro hS ff G
  have h13 := secondGluingStage_listed_effective_of_resolutionInterpolation K F X π RC hβ h6a (hEff hS) hS G
  obtain ⟨h4, h5⟩ := secondStagePiecesListed_upper_of_lower K F X π RC hβ h9 hPG hS G h13
  exact ⟨h13.1, h13.2.1, h13.2.2, h4, h5⟩

end Main

end Foliation.AllRanks.Global.ListedStructures
