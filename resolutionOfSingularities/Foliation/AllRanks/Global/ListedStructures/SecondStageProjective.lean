import Foliation.AllRanks.Global.ListedStructures.SecondStagePieces

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem upperPreimageIsBlowup_of (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (h11 : SecondStagePiecesListed K F X π RC) : UpperPreimageIsBlowup K F X π RC := by
  intro hS ff G
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨⟨hLP, -, ⟨c0, hc0I, hc0C, hSig⟩, -⟩, -, hpr, -, ⟨-, -, -, -, -, -, tYY1, hY1⟩⟩ := h11 hS ff G
  obtain ⟨hJ₀, ⟨hBne, hBM₀, hOT₀, -, -⟩, -⟩ := G.first.listedStructure₀
  obtain ⟨hJ₁, ⟨-, hBM₁, hOT₁, -, -⟩, -⟩ := G.first.listedStructure₁
  have hvar₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1
  have hW₀ : IsNormalVariety (normalizedBlowup ff.model G.first.ideal₀) := hvar₀.1
  have hO₀ : LiesOver (normalizedBlowup ff.model G.first.ideal₀) ff.model := hvar₀.2.1.1
  have hV₀W : IsOpenSubspace G.first.V₀ (normalizedBlowup ff.model G.first.ideal₀) := (hOT₀.1 hBne).2.1
  have hvar₁ := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ₁.1
  have hW₁ : IsNormalVariety (normalizedBlowup ff.model G.first.ideal₁) := hvar₁.1
  have hO₁ : LiesOver (normalizedBlowup ff.model G.first.ideal₁) ff.model := hvar₁.2.1.1
  have oχ : IsOpenSubspace G.first.chiNonneg₀ (normalizedBlowup ff.model G.first.ideal₀) := GluingBlowupData.isOpenIn_posPart hW hW₀ hO₀ hV₀W G.first.seeχ₀.1
  have o2 : IsOpenSubspace (G.first.psiLe₀ 2) (normalizedBlowup ff.model G.first.ideal₀) :=
    GluingBlowupData.isOpenIn_posPart hW hW₀ hO₀ hV₀W (GluingDivisorData.sees_neg (G.first.seeψ₀ 2 two_mem_thresholdLevels).1)
  have o' : IsOpenSubspace G.first.enlargedV₀ (normalizedBlowup ff.model G.first.ideal₀) := isOpenIn_union oχ o2
  have hsub : G.first.enlargedV₀ ⊆ G.first.V₀ := Set.union_subset (fun R h => h.1) (fun R h => h.1)
  obtain ⟨-, -, hoff₀, -, -, -, -, -⟩ := h9 hS ff G.first
  obtain ⟨-, tY1, hY1off, -, -, -, -⟩ := upperRegionListed_of_offBBookkeeping K F X π hβ h9 hS ff G.first
  have oY1 : IsOpenSubspace G.first.upperRegion (normalizedBlowup ff.model G.first.ideal₁) := firstGluingStage_isOpenIn_upperRegion_nbl K F X π h9 hS G.first

  obtain ⟨W5, hW5⟩ := hLP.1.1
  obtain ⟨hBM5, hSig5, -⟩ := hW5.1 hBne
  obtain ⟨J5, hJ5, hW5e⟩ := hBM5
  subst hW5e
  have hvar5 := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ5.1
  have hWf : IsNormalVariety (normalizedBlowup ff.model J5) := hvar5.1
  have hO5 : LiesOver (normalizedBlowup ff.model J5) ff.model := hvar5.2.1.1
  have hSigLoc : ∀ R ∈ G.resolvedPiece, IsLocalSubalgebra R := fun R hR => Seeing.isLocalSubalgebra_of_mem_isVariety hWf (hSig5.1 hR)

  have hcW1 := (ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hW₁) hO₁ hJ5.1
  have hcI : IsCoherentIdeal (normalizedBlowup ff.model G.first.ideal₁) (pullback ff.model J5) := hcW1.1
  have hcC : IsCosupportedIn (normalizedBlowup ff.model G.first.ideal₁) (pullback ff.model J5) (pullback ff.model ff.β) := hcW1.2.1 _ hJ5.2
  have hpJ1 : IsCoherentIdeal (normalizedBlowup ff.model J5) (pullback ff.model G.first.ideal₁) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self hWf) hO5 hJ₁.1).1
  have hmul := (ChartProperties.normalizedBlowupProperties k).mul hW hJ5.1 hJ₁.1
  have hmul' := (ChartProperties.normalizedBlowupProperties k).mul hW hJ₁.1 hJ5.1
  have hEq : normalizedBlowup (normalizedBlowup ff.model G.first.ideal₁) (pullback ff.model J5) = normalizedBlowup (normalizedBlowup ff.model J5) (pullback ff.model G.first.ideal₁) := by
    rw [← hmul'.1, ← hmul.2, hmul.1]

  have hJJ : IsFrameSupportedIdeal ff.model ff.β (mulIdeal G.first.ideal₁ J5) :=
    ⟨((ChartProperties.idealSheafAxioms k).ops hJ₁.1 hJ5.1).1, ((ChartProperties.idealSheafAxioms k).ops_cos (Seeing.isOpenIn_self hW) hJ₁.1 hJ5.1 hJ₁.2).1 hJ5.2⟩
  have hBMj : IsFrameBlowupModel ff.model ff.β (normalizedBlowup (normalizedBlowup ff.model G.first.ideal₁) (pullback ff.model J5)) := ⟨_, hJJ, hmul'.1.symm⟩
  have hWj : IsNormalVariety (normalizedBlowup (normalizedBlowup ff.model G.first.ideal₁) (pullback ff.model J5)) := (Seeing.isFrameBlowupModel_isVariety_modif hW hBMj).1

  have hYY1j : ∀ R ∈ G.upperPreimageAboveFive, R ∈ normalizedBlowup (normalizedBlowup ff.model G.first.ideal₁) (pullback ff.model J5) := by
    intro R hR
    obtain ⟨⟨hRS, R₀, hR₀, hd⟩, -⟩ := hR
    have hR5 : R ∈ normalizedBlowup ff.model J5 := hSig5.1 hRS
    have h3 : R ∈ preimageModel G.resolvedPiece (effectiveLocus ff.model (G.first.pψ 3) G.first.enlargedV₀) := by
      refine ⟨hRS, R₀, ?_, hd⟩
      rw [posPart_inter (W := ff.model) (G.first.pψ 3) hsub]
      exact ⟨Or.inl hR₀.1.1, hR₀.2⟩
    rw [hEq]
    exact ((ChartProperties.normalizedBlowupChartDescription k).of_princ hWf hpJ1 hR5).2 (hpr R h3)
  refine ⟨pullback ff.model J5, fun A hA hsp => hcI A hA (hsp.trans oY1.1), fun R hR => hcC R (oY1.1 hR), ?_⟩
  rw [((ChartProperties.normalizedBlowupChartDescription k).res hW₁ hcI oY1).1]
  ext R
  constructor
  · intro hR
    exact ⟨hYY1j R hR, hY1 R hR⟩
  · rintro ⟨hRj, R₁, hR₁, hd⟩
    by_cases hB : ff.IsOverResidualLocus R
    · obtain ⟨w, hc, -⟩ := FrameOfVariety.exists_isDivisorialPoint_centre hW hβ' (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ' hBMj) hRj hB
      have hw1 : w ∈ tube ff.model ff.β G.first.upperRegion := ⟨R₁, hR₁, Seeing.centre_of_dominates hc hd⟩
      rw [tY1, ← tYY1] at hw1
      obtain ⟨R', hR', hc'⟩ := hw1
      have e : R' = R := (ChartProperties.valuationPointAxioms k).cen_uniq hWj (hYY1j R' hR') hRj hc' hc
      subst e
      exact hR'
    · have h1 : (1 : K) ∈ pullback ff.model ff.β R := by
        by_contra h; exact hB h

      have hiffj := (normalizedBlowupStaysOpenInModel k K ff.model ff.β hW hβ' _ (normalizedBlowup ff.model G.first.ideal₁) hBM₁ (Seeing.isOpenIn_self hW₁)
        (pullback ff.model J5) hcI hcC).1.2.1 R
      have hRW1 : R ∈ normalizedBlowup ff.model G.first.ideal₁ := (hiffj.1 ⟨hRj, h1⟩).1
      have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hW₁ hRW1
      have e : R = R₁ := (ChartProperties.normalVarietyProperties k).dom_eq hW₁ hRW1 (oY1.1 hR₁) hRl (Seeing.dominates_refl R) hd
      subst e
      have hm : R ∈ {R | R ∈ G.first.upperRegion ∧ ¬ ff.IsOverResidualLocus R} := ⟨hR₁, hB⟩
      rw [hY1off] at hm
      obtain ⟨hRV₀, hRV₁, -⟩ := hm
      have hm0 : R ∈ {R | R ∈ G.first.V₀ ∧ R ∈ G.first.V₁ ∧ ¬ ff.IsOverResidualLocus R} := ⟨hRV₀, hRV₁, hB⟩
      rw [← hoff₀] at hm0
      have hRc : R ∈ G.first.overBOrCommon₀ := hm0.1
      have hR3 : R ∈ G.first.psiGe₀ 3 :=
        mem_posPart_of_one_mem_pull hW hW₀ hO₀ hV₀W.1 hβ' (G.first.seeψ₀ 3 three_mem_thresholdLevels).1 hRV₀ h1
      have hRV' : R ∈ G.first.enlargedV₀ := Or.inl hRc.1
      have hRS : R ∈ G.resolvedPiece := by
        have hiff := (normalizedBlowupStaysOpenInModel k K ff.model ff.β hW hβ' _ G.first.enlargedV₀ hBM₀ o' c0 hc0I hc0C).1.2.1 R
        rw [← hSig] at hiff
        exact (hiff.2 ⟨hRV', h1⟩).1
      have hRYY : R ∈ G.upperPreimage := ⟨hRS, R, ⟨hRc, hR3⟩, Seeing.dominates_refl R⟩
      have hYYdom : ∀ R' ∈ G.upperPreimage, IsLocalSubalgebra R' ∧ ∃ R ∈ G.first.V₀, Dominates R' R := fun R' h =>
        ⟨hSigLoc R' h.1, by obtain ⟨R₀, hR₀, hd⟩ := h.2; exact ⟨R₀, hR₀.2.1, hd⟩⟩
      have hs5 : SeesPresentationStrongly ff.model ff.β G.upperPreimage (G.first.pψ 5) (G.first.pψm 5) :=
        seesPresentationStrongly_of_forall_dominates hW hW₀ hO₀ hV₀W.1 (G.first.seeψ₀ 5 five_mem_thresholdLevels) hYYdom
      exact mem_posPart_of_one_mem_pull hW hWf hO5 (by intro R h; exact hSig5.1 h.1) hβ' hs5.1 hRYY h1

end Foliation.AllRanks.Global.ListedStructures
