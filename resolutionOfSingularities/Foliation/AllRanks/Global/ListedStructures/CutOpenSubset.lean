import Foliation.AllRanks.Global.ListedStructures.GluingStatements
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame
import Foliation.AllRanks.Global.FoliationFreePatching.SeeingPresentations
import Foliation.Curves.GlobalStep.ChartsAndPositiveParts
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section helpers
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem sees_mono {W : Model k K} {β : IdealSheaf k K} {V V' : Model k K} {p : IdealQuotientPresentation k K} (h : SeesPresentation W β V p)
    (hsub : V' ⊆ V) : SeesPresentation W β V' p :=
  ⟨h.1, fun R hR => h.2 R (hsub hR)⟩

theorem seesPresentationStrongly_mono {W : Model k K} {β : IdealSheaf k K} {V V' : Model k K} {p p' : IdealQuotientPresentation k K}
    (h : SeesPresentationStrongly W β V p p') (hsub : V' ⊆ V) : SeesPresentationStrongly W β V' p p' :=
  ⟨sees_mono h.1 hsub, sees_mono h.2.1 hsub, h.2.2⟩

theorem posPart_inter {W : Model k K} (p : IdealQuotientPresentation k K) {V V' : Model k K} (hsub : V' ⊆ V) :
    effectiveLocus W p V' = V' ∩ effectiveLocus W p V := by
  ext R
  constructor
  · rintro ⟨hR, hq⟩; exact ⟨hR, hsub hR, hq⟩
  · rintro ⟨hR, -, hq⟩; exact ⟨hR, hq⟩

theorem isOpenIn_of_subset {U V W : Model k K} (h : IsOpenSubspace U W) (hsub : U ⊆ V) : IsOpenSubspace U V :=
  ⟨hsub, h.2⟩

theorem isOpenIn_union {U U' V : Model k K} (h : IsOpenSubspace U V) (h' : IsOpenSubspace U' V) : IsOpenSubspace (U ∪ U') V :=
  ⟨Set.union_subset h.1 h'.1, fun R hR => by
    rcases hR with hR | hR
    · obtain ⟨A, hA, hRA, hAU⟩ := h.2 R hR; exact ⟨A, hA, hRA, hAU.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, hRA, hAU⟩ := h'.2 R hR; exact ⟨A, hA, hRA, hAU.trans Set.subset_union_right⟩⟩

end helpers

section res
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem mem_posPart_of_one_mem_pull {W W' V : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hO : LiesOver W' W)
    (hVW' : V ⊆ W') {β : IdealSheaf k K} (hβ : IsCoherentIdeal W β) {p : IdealQuotientPresentation k K} (hs : SeesPresentation W β V p) {R : Subalgebra k K}
    (hR : R ∈ V) (h1 : (1 : K) ∈ pullback W β R) : R ∈ effectiveLocus W p V := by
  obtain ⟨R₀, hR₀, hd⟩ := hO R (hVW' hR)
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hW' (hVW' hR)
  obtain ⟨e₁, he1⟩ := (hs.2 R hR).1
  obtain ⟨e₂, he2⟩ := (hs.2 R hR).2
  have u1 := Seeing.pull_generator_isUnitIn_of_one_mem_pull hW hβ hs.1.1.1 hs.1.1.2 hR₀ hRl hd h1 he1
  have u2 := Seeing.pull_generator_isUnitIn_of_one_mem_pull hW hβ hs.1.2.1.1 hs.1.2.1.2 hR₀ hRl hd h1 he2
  refine ⟨hR, e₁ / e₂, ⟨e₁, e₂, u1.2.1, u2.2.1, he1, he2, rfl⟩, ?_⟩
  rw [div_eq_mul_inv]
  exact R.mul_mem u1.1 u2.2.2

end res

section D1
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem five_mem_thresholdLevels : (5 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
theorem eight_mem_thresholdLevels : (8 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
theorem nine_mem_thresholdLevels : (9 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]

theorem firstGluingStage_isOpenIn_V₁_isFrameBlowupModel (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (G : FirstGluingStage ff) :
    ff.residualLocus.Nonempty ∧ IsNormalVariety (normalizedBlowup ff.model G.ideal₁) ∧ LiesOver (normalizedBlowup ff.model G.ideal₁) ff.model ∧ IsOpenSubspace G.V₁ (normalizedBlowup ff.model G.ideal₁) ∧
      IsFrameBlowupModel ff.model ff.β (normalizedBlowup ff.model G.ideal₁) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hJ₁, ⟨hBne, hBM, hOT, -, -⟩, -⟩ := G.listedStructure₁
  have hvar := (ChartProperties.normalizedBlowupChartDescription k).var ff.isNormalVariety hJ₁.1
  exact ⟨hBne, hvar.1, hvar.2.1.1, (hOT.1 hBne).2.1, hBM⟩

theorem upperRegionListed_of_offBBookkeeping_of_restrict (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π) (hL3b : ListedPieceRestrictOpen K F X π) :
    UpperRegionListed K F X π := by
  intro hS ff G
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨hJ₁, ⟨-, -, -, hLP, -⟩, heff⟩ := G.listedStructure₁
  obtain ⟨hBne, hW₁, hO₁, hV₁W, hBM⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS G
  have h9' := h9 hS ff G
  have oχ : IsOpenSubspace G.chiNonneg₁ (normalizedBlowup ff.model G.ideal₁) := GluingBlowupData.isOpenIn_posPart hW hW₁ hO₁ hV₁W G.seeχ₁.1
  have o5 : IsOpenSubspace (G.psiGe₁ 5) (normalizedBlowup ff.model G.ideal₁) :=
    GluingBlowupData.isOpenIn_posPart hW hW₁ hO₁ hV₁W (G.seeψ₁ 5 (five_mem_thresholdLevels)).1
  have o9 : IsOpenSubspace (G.psiGe₁ 9) (normalizedBlowup ff.model G.ideal₁) :=
    GluingBlowupData.isOpenIn_posPart hW hW₁ hO₁ hV₁W (G.seeψ₁ 9 (nine_mem_thresholdLevels)).1
  have oc : IsOpenSubspace G.overBOrCommon₁ (normalizedBlowup ff.model G.ideal₁) := ⟨h9'.2.1.1.trans oχ.1, h9'.2.1.2⟩
  have hY : G.upperRegion = (G.chiNonneg₁ ∩ G.psiGe₁ 5) ∩ G.overBOrCommon₁ := by
    ext R; simp only [FirstGluingStage.upperRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  have oY : IsOpenSubspace G.upperRegion (normalizedBlowup ff.model G.ideal₁) := by
    rw [hY]; exact (ChartProperties.normalVarietyProperties k).inter ((ChartProperties.normalVarietyProperties k).inter oχ o5) oc
  have hcχ : G.overBOrCommon₁ ⊆ G.chiNonneg₁ := fun R h => h.1
  have hχV : G.chiNonneg₁ ⊆ G.V₁ := fun R h => h.1
  have hYV : G.upperRegion ⊆ G.V₁ := fun R h => hχV h.1
  have oYV : IsOpenSubspace G.upperRegion G.V₁ := isOpenIn_of_subset oY hYV
  have hYc : G.upperRegion = effectiveLocus ff.model (G.pψ 5) G.overBOrCommon₁ := by
    ext R
    constructor
    · rintro ⟨-, ⟨-, hq⟩, hc⟩; exact ⟨hc, hq⟩
    · rintro ⟨hc, hq⟩; exact ⟨hcχ hc, ⟨hχV (hcχ hc), hq⟩, hc⟩
  have hss := seesPresentationStrongly_mono (G.seeψ₁ 5 five_mem_thresholdLevels) (fun R h => hχV (hcχ h))
  have t7 := (strongSeeingSplits k K ff.model ff.β hW hβ' (normalizedBlowup ff.model G.ideal₁) G.overBOrCommon₁ hBM oc _ _ hss).2.2
  have hfn := G.ψ_fn 5 five_mem_thresholdLevels
  have tube : Curves.GlobalStep.tube ff.model ff.β G.upperRegion = {w | 0 ≤ G.χ w ∧ 5 ≤ G.ψ w} := by
    rw [hYc, t7, h9'.2.2.2.2.2.2.2, hfn]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  have offB : {R | R ∈ G.upperRegion ∧ ¬ ff.IsOverResidualLocus R} = {R | R ∈ G.overBOrCommon₁ ∧ ¬ ff.IsOverResidualLocus R} := by
    ext R
    constructor
    · rintro ⟨hR, hB⟩; exact ⟨hR.2.2, hB⟩
    · rintro ⟨hR, hB⟩
      have h1 : (1 : K) ∈ pullback ff.model ff.β R := not_not.1 hB
      exact ⟨⟨hcχ hR, mem_posPart_of_one_mem_pull hW hW₁ hO₁ hV₁W.1 hβ' (G.seeψ₁ 5 five_mem_thresholdLevels).1
        (hχV (hcχ hR)) h1, hR⟩, hB⟩
  refine ⟨oYV, tube, offB.trans h9'.2.2.2.1, hL3b hS ff G.V₁ G.upperRegion G.list₁ hLP oYV,
    fun a R hR => heff a R (hYV hR), ?_, ?_⟩
  · exact isOpenIn_union oYV (isOpenIn_of_subset o9 (fun R h => h.1))
  · rw [posPart_inter (G.pψ 9) hYV]; rfl

end D1

end Foliation.AllRanks.Global.ListedStructures
