import Foliation.AllRanks.Global.ListedStructures.ListResolutionExtension

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section Main
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem finalStagePiecesListedForKummer_of_summary (hL3 : FieldCriterion.ResolutionForLists K F X π) (hL4 : TauDataAdmissible K F X π (kummerResolutionRel K F X π)) (hD1 : UpperRegionListed K F X π)
    (hL3b : TauBlowupCompatible K F X π (kummerResolutionRel K F X π)) (hL11 : SecondStagePiecesListed K F X π (kummerResolutionRel K F X π))
    (hL2a : ListedPieceOfListLE K F X π) (hL3c : ListedPieceUnion K F X π) (hPG : ListedPieceIsPreGood K F X π)
    (hL6b : InvariantInterpolation K F X π) :
    FinalStagePiecesListed K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π) := by
  intro hS ff G
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := FieldCriterion.frameReducedIdealIsIdeal_holds k E K F X π hS ff
  obtain ⟨-, -, -, ⟨-, htA4, -, hpre9⟩, ⟨hiC, hiInv, hYYs⟩, hEff4, hLP4⟩ :=
    listResolutionExtendsForKummer_of K F X π hL3 hL4 hD1 hL3b hL11 hL2a hL3c hPG hS ff G.resolution
  obtain ⟨-, -, p3, -⟩ := listResolutionChoice_isListedPiece_isEffective_preimageModel_eq K F X π hL3 hL4 hD1 hS ff G.resolution
  obtain ⟨hBne, hW₁, -, hV₁W, -⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS G.first
  obtain ⟨hY₁V₁, -, -, -, -, -, hY₁9⟩ := hD1 hS ff G.first
  obtain ⟨hO8, -⟩ := middlePreimage_isOpenIn_tauBlowup K F X π (kummerResolutionRel K F X π) hD1 hL3b hL4 hS ff G.resolution.blowupChoice
  have hY₁sub : G.first.upperRegion ⊆ normalizedBlowup ff.model G.first.ideal₁ := fun R hR => hV₁W.1 (hY₁V₁.1 hR)

  have hpreLe8 : preimageModel G.upperPiece G.second.middlePreimage = G.resolution.middleResolvedPart := by
    ext R
    constructor
    · rintro ⟨hR, R0, hR0, hd⟩
      refine ⟨?_, R0, hR0, hd⟩
      rcases hR with hR | hR
      · exact hR
      · have hR0τ : R0 ∈ normalizedBlowup G.first.upperRegion G.resolution.blowupChoice.tauIdeal := hO8.1 hR0
        obtain ⟨R1, hR1, hd1⟩ := exists_dominates_of_mem_nbl hR0τ
        have hRW : R ∈ normalizedBlowup ff.model G.first.ideal₁ := hV₁W.1 hR.1
        have e : R = R1 := LogOrder.eq_of_dominates_of_mem_variety (subalgebraSpectrumProperties k) hW₁ (Seeing.isLocalSubalgebra_of_mem_isVariety hW₁ hRW)
          hRW (hY₁sub hR1) (dominates_refl R) (dominates_trans hd hd1)
        have hm : R ∈ G.first.upperRegion ∩ G.first.psiGe₁ 9 := ⟨by rw [e]; exact hR1, hR⟩
        rw [hY₁9] at hm
        have htr : R ∈ G.resolution.blowupChoice.second.first.trivialLocus := Or.inl hm
        rw [← p3] at htr
        exact htr.1
    · rintro ⟨hR, R0, hR0, hd⟩
      exact ⟨Or.inl hR, R0, hR0, hd⟩

  have v2 := (hL11 hS ff G.second).2.2.2.2
  have hLPYY1 : IsListedPiece ff G.second.upperPreimageAboveFive G.second.upperPreimageList := v2.2.2.1
  have hLP8 : IsListedPiece ff G.second.middlePreimage G.second.upperPreimageList := v2.2.2.2.2.1
  have hEff8 : DivisorList.IsEffective G.second.middlePreimage G.second.upperPreimageList := v2.2.2.2.2.2.1
  have htYY1 : tube ff.model ff.β G.second.upperPreimageAboveFive = {w | 0 ≤ G.first.χ w ∧ 5 ≤ G.first.ψ w} := v2.2.2.2.2.2.2.1
  have hV₀W : G.first.V₀ ⊆ normalizedBlowup ff.model G.first.ideal₀ := ((G.first.listedStructure₀.2.1.2.2.1).1 hBne).2.1.1
  have hdomYY1 : ∀ R ∈ G.second.upperPreimageAboveFive, ∃ R₀ ∈ G.first.V₀, Dominates R R₀ := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hR.1.2
    exact ⟨R₀, hR₀.1.1.1, hd⟩
  have hdom8 : ∀ R ∈ G.second.middlePreimage, ∃ R₀ ∈ G.first.V₀, Dominates R R₀ := fun R hR => hdomYY1 R hR.1
  have q6 : (6 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q7 : (7 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have q8 : (8 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have lYY1 := isLocalSubalgebra_of_isListedPiece hBne hLPYY1
  have l8 := isLocalSubalgebra_of_isListedPiece hBne hLP8
  have hss6 := seesPresentationStrongly_of_dominates hW G.first.listedStructure₀.1.1 hV₀W l8 hdom8 (G.first.seeψ₀ 6 q6)
  have hss7 := seesPresentationStrongly_of_dominates hW G.first.listedStructure₀.1.1 hV₀W l8 hdom8 (G.first.seeψ₀ 7 q7)
  have hss8 := seesPresentationStrongly_of_dominates hW G.first.listedStructure₀.1.1 hV₀W lYY1 hdomYY1 (G.first.seeψ₀ 8 q8)
  have hfn7 : (G.first.pψ 7).toFun ff.model ff.β = fun w => G.first.ψ w - ((6 + 1 : ℚ) : ℝ) := by
    rw [G.first.ψ_fn 7 q7]; funext w; norm_num
  have hiI : IsCoherentIdeal G.second.middlePreimage G.resolution.blowupIdeal := fun A hA hAV => G.resolution.blowupIdeal_spec.1 A hA (hAV.trans hO8.1)
  obtain ⟨l1, l2, l3, l4⟩ := hL6b hS ff G.second.middlePreimage G.second.upperPreimageList G.first.ψ 6 (G.first.pψ 6) (G.first.pψm 6) (G.first.pψ 7) (G.first.pψm 7)
    G.resolution.blowupIdeal G.cutConstantSix hBne hLP8 (G.first.ψ_N 6 q6) hss6 (G.first.ψ_fn 6 q6) (G.first.ψ_N 7 q7) hss7 hfn7 hiI hiC hiInv G.cutConstantSix_pos
    G.dvd_cutConstantSix G.val_le_cutConstantSix

  obtain ⟨W'', hW''⟩ := hLPYY1.1.1
  obtain ⟨hBM'', hYY1o, -⟩ := hW''.1 hBne
  have l0 := strongSeeingNeg k K ff.model ff.β hW hβ _ _ hBM'' hYY1o (G.first.pψ 8) (G.first.pψm 8) (G.first.ψ_N 8 q8) hss8
  have t8 := (strongSeeingSplits k K ff.model ff.β hW hβ _ _ hBM'' hYY1o _ _ l0.2).2.2
  have htle8 : tube ff.model ff.β G.second.middlePreimage = slab G.first.χ G.first.ψ 5 8 := by
    show tube ff.model ff.β (effectiveLocus ff.model (G.first.pψ 8).neg G.second.upperPreimageAboveFive) = _
    rw [t8, l0.1, G.first.ψ_fn 8 q8, htYY1]
    ext w
    simp only [slab, Set.mem_inter_iff, Set.mem_setOf_eq]
    push_cast
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by linarith⟩
  have effA3 : DivisorList.IsEffective G.middlePiece G.middleList := by
    intro x R hR f hf
    show f ∈ (R : Set K)
    refine Submodule.span_induction (p := fun y _ => y ∈ (R : Set K)) ?_ R.zero_mem
      (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun r _ _ hb => ?_) hf
    · rintro y ⟨R0, hR0, hd, hy⟩
      exact hd.1 (hEff8 x R0 hR0 hy)
    · rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hb
  refine ⟨⟨hLP4, hEff4, htA4, hpre9, hpreLe8, hYYs, hiInv, hiC⟩, ⟨l1, effA3, l2.trans htle8, l3, ?_⟩⟩
  rw [hYYs]; exact l4

end Main

end Foliation.AllRanks.Global.ListedStructures
