import Foliation.AllRanks.Global.ListedStructures.BlowupStageAssembly

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem two_mem_thresholdLevels : (2 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
theorem three_mem_thresholdLevels : (3 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]

theorem isFrameLocalization_of_isFrameOpen (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (hBne : ff.residualLocus.Nonempty)
    {V : Model k K} (hT : ff.IsFrameOpen V) {R : Subalgebra k K} (hR : R ∈ V) : IsLocalSubalgebra R := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨W', hW'⟩ := hT
  obtain ⟨⟨J, hJ, rfl⟩, hVo, -⟩ := hW'.1 hBne
  exact Seeing.isLocalSubalgebra_of_mem_isVariety ((ChartProperties.normalizedBlowupChartDescription k).var ff.isNormalVariety hJ.1).1 (hVo.1 hR)

theorem secondGluingStage_listed_effective_of_resolutionInterpolation (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h6a : ResolutionInterpolation K F X π RC)
    (hEff : ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (aa : IdealSheaf k K) (Y : Model k K)
      (La' : DivisorList k K), IsListedPiece ff V La → IsCoherentIdeal V aa → IsCosupportedIn V aa (pullback ff.model ff.β) →
      RC ff V La aa Y La' → La.IsEffective V → La'.IsEffective Y)
    (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (G : SecondGluingStage RC ff) :
    (IsListedPiece ff G.resolvedPiece G.resolvedList ∧ DivisorList.IsEffective G.resolvedPiece G.resolvedList ∧
      (∃ c : IdealSheaf k K, IsCoherentIdeal G.first.enlargedV₀ c ∧ IsCosupportedIn G.first.enlargedV₀ c (pullback ff.model ff.β) ∧ G.resolvedPiece = normalizedBlowup G.first.enlargedV₀ c) ∧
      tube ff.model ff.β G.resolvedPiece = tube ff.model ff.β G.first.enlargedV₀) ∧
    preimageModel G.resolvedPiece (effectiveLocus ff.model (G.first.pψ 2).neg G.first.enlargedV₀) = effectiveLocus ff.model (G.first.pψ 2).neg G.first.enlargedV₀ ∧
    (∀ R ∈ preimageModel G.resolvedPiece (effectiveLocus ff.model (G.first.pψ 3) G.first.enlargedV₀), IsPrincipalAt (pullback ff.model G.first.ideal₁) R) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨hJ₀, ⟨hBne, hBM₀, hOT₀, hLP₀, -⟩, heff₀⟩ := G.first.listedStructure₀
  have hvar₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1
  have hW₀ : IsNormalVariety (normalizedBlowup ff.model G.first.ideal₀) := hvar₀.1
  have hO₀ : LiesOver (normalizedBlowup ff.model G.first.ideal₀) ff.model := hvar₀.2.1.1
  have hV₀W : IsOpenSubspace G.first.V₀ (normalizedBlowup ff.model G.first.ideal₀) := (hOT₀.1 hBne).2.1
  have oχ : IsOpenSubspace G.first.chiNonneg₀ (normalizedBlowup ff.model G.first.ideal₀) := GluingBlowupData.isOpenIn_posPart hW hW₀ hO₀ hV₀W G.first.seeχ₀.1
  have o2 : IsOpenSubspace (G.first.psiLe₀ 2) (normalizedBlowup ff.model G.first.ideal₀) :=
    GluingBlowupData.isOpenIn_posPart hW hW₀ hO₀ hV₀W (GluingDivisorData.sees_neg (G.first.seeψ₀ 2 two_mem_thresholdLevels).1)
  have o' : IsOpenSubspace G.first.enlargedV₀ (normalizedBlowup ff.model G.first.ideal₀) := isOpenIn_union oχ o2
  have hsub : G.first.enlargedV₀ ⊆ G.first.V₀ := Set.union_subset (fun R h => h.1) (fun R h => h.1)
  have oV : IsOpenSubspace G.first.enlargedV₀ G.first.V₀ := isOpenIn_of_subset o' hsub
  have hLP' : IsListedPiece ff G.first.enlargedV₀ G.first.list₀ := isListedPiece_restrict K F X π hS ff _ _ _ hLP₀ oV
  have hOV : LiesOver G.first.enlargedV₀ ff.model := fun R hR => hO₀ R (o'.1 hR)
  have hss2 := seesPresentationStrongly_mono (G.first.seeψ₀ 2 two_mem_thresholdLevels) hsub
  have hss3 := seesPresentationStrongly_mono (G.first.seeψ₀ 3 three_mem_thresholdLevels) hsub
  have hfn3 : (G.first.pψ 3).toFun ff.model ff.β = fun w => G.first.ψ w - (((2 : ℚ) + 1 : ℚ) : ℝ) := by
    rw [G.first.ψ_fn 3 three_mem_thresholdLevels]; norm_num
  have hpJ₁ := (ChartProperties.idealSheafAxioms k).pull_idl hW ⟨subset_rfl, o'.2⟩ hOV G.first.listedStructure₁.1.1
  obtain ⟨hL1, hproj, htube, hle, -, -, hpr⟩ := h6a hS ff G.first.enlargedV₀ G.first.list₀ G.first.ψ 2 (G.first.pψ 2) (G.first.pψm 2)
    (G.first.pψ 3) (G.first.pψm 3) (pullback ff.model G.first.ideal₁) G.cutConstant hBne hLP' (G.first.ψ_N 2 two_mem_thresholdLevels) hss2
    (G.first.ψ_fn 2 two_mem_thresholdLevels) (G.first.ψ_N 3 three_mem_thresholdLevels) hss3 hfn3 hpJ₁.1 (hpJ₁.2.1 _ G.first.listedStructure₁.1.2)
    G.cutConstant_pos G.dvd_cutConstant G.val_le_cutConstant G.resolvedPiece G.resolvedList G.isResolution
  have hbb := ((cutOffIdealsExist k K ff.model ff.β hW hβ' (normalizedBlowup ff.model G.first.ideal₀) G.first.enlargedV₀ hBM₀ o' G.first.ψ 2 (G.first.pψ 2)
    (G.first.pψm 2) (G.first.ψ_N 2 two_mem_thresholdLevels) hss2 (G.first.ψ_fn 2 two_mem_thresholdLevels)).2 G.cutConstant G.cutConstant_pos G.dvd_cutConstant).1
  have haaI : IsCoherentIdeal G.first.enlargedV₀ (addIdeal (pullback ff.model G.first.ideal₁) (cutOffIdealPos ff.model (G.first.pψ 2) (G.first.pψm 2) G.cutConstant)) :=
    ((ChartProperties.idealSheafAxioms k).ops hpJ₁.1 hbb.1).2.1
  have haaC : IsCosupportedIn G.first.enlargedV₀ (addIdeal (pullback ff.model G.first.ideal₁) (cutOffIdealPos ff.model (G.first.pψ 2) (G.first.pψm 2) G.cutConstant)) (pullback ff.model ff.β) :=
    ((ChartProperties.idealSheafAxioms k).ops_cos ⟨subset_rfl, o'.2⟩ hpJ₁.1 hbb.1 (hpJ₁.2.1 _ G.first.listedStructure₁.1.2)).2.1
  refine ⟨⟨hL1, hEff _ _ _ _ _ _ hLP' haaI haaC G.isResolution (fun a R hR => heff₀ a R (hsub hR)), hproj, htube⟩, hle, ?_⟩
  intro R hR
  obtain ⟨hR0, R₀, hR₀, hd⟩ := hR
  obtain ⟨g, hg⟩ := hpr R ⟨hR0, R₀, hR₀, hd⟩
  have hV'v : IsNormalVariety G.first.enlargedV₀ := isVarietyOfIsOpen k _ _ _ hW₀ o' ⟨R₀, hR₀.1⟩
  have hRl : IsLocalSubalgebra R := isFrameLocalization_of_isFrameOpen K F X π hS hBne hL1.1.1 hR0
  refine ⟨g, ?_⟩
  rw [← (ChartProperties.idealSheafAxioms k).pull_pull hW hV'v hOV hRl ⟨R₀, hR₀.1, hd⟩]
  exact hg

end Foliation.AllRanks.Global.ListedStructures
