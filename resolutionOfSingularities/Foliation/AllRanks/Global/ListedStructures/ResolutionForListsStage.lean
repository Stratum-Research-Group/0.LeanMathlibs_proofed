import Foliation.AllRanks.Global.ListedStructures.ListedStructureUnionAssembly
import Foliation.AllRanks.Global.FoliationFreePatching.CutOffIdeals

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section Main
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem mem_invertibleLocus_of_mem_trivialLocus (hL4 : TauDataAdmissible K F X π (kummerResolutionRel K F X π)) (hS : FoliationSetting K F X π) (ff : FrameData K F X π)
    (S : BlowupChoice (kummerResolutionRel K F X π) ff) : ∀ R ∈ S.second.first.trivialLocus, R ∈ FieldCriterion.invertibleLocus S.second.first.upperRegion S.tauIdeal S.tauDivisorList := by
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨-, -, -, -, -, -, hcτ, hD⟩ := hL4 hS ff S
  intro R hR
  have hRY : R ∈ S.second.first.upperRegion := by
    rcases hR with h | h
    · exact h.1
    · exact h.1
  refine ⟨hRY, ⟨1, one_ne_zero, ?_⟩, fun R' hR' hd c => hD c R' ⟨hR', R, hR, hd⟩⟩
  rw [hcτ R hR]
  exact (spanIn_singleton_of_isUnitIn ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩).symm

theorem eq_carrier_of_one_mem_of_isOpenIn {k K : Type u} [Field k] [Field K] [Algebra k K] {V W'' : Model k K} (hV : IsOpenSubspace V W'')
    {i : IdealSheaf k K} (hi : IsCoherentIdeal V i) {R : Subalgebra k K} (hR : R ∈ V) (h1 : (1 : K) ∈ i R) :
    i R = (R : Set K) := by
  obtain ⟨A, hA, hRA, hsA⟩ := hV.2 R hR
  obtain ⟨T, -, hTA, -, hT⟩ := hi A hA hsA
  have hAR : (A : Set K) ⊆ (R : Set K) := by
    obtain ⟨p, -, rfl⟩ := hRA
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  rw [hT R hRA] at h1 ⊢
  ext x
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ => y ∈ (R : Set K)) (fun t ht => hAR (hTA ht)) R.zero_mem
      (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun a _ _ hb => ?_) hx
    rw [Subalgebra.smul_def]
    exact R.mul_mem a.2 hb
  · intro hx
    have h2 := Submodule.smul_mem (Submodule.span R T) (⟨x, hx⟩ : R) h1
    have h3 : x ∈ Submodule.span R T := by simpa [Subalgebra.smul_def] using h2
    exact h3

theorem listResolutionExists_kummerResolutionRel_kummerListResolutionRel_of_resolutionForLists (hL3 : FieldCriterion.ResolutionForLists K F X π) (hRES : Stages.RootStackResolutionInCharts k E FieldCriterion.goodAdmissibleCoverFn)
    (hL4 : TauDataAdmissible K F X π (kummerResolutionRel K F X π)) : ListResolutionExists K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π) := by
  intro hS ff S
  have hom := mem_invertibleLocus_of_mem_trivialLocus K F X π hL4 hS ff S
  obtain ⟨hLP, hI, hC, hML, hME, -, -, -⟩ := hL4 hS ff S
  have hData : FieldCriterion.ListedBlowupData K F X π ff S.second.first.upperRegion S.second.first.list₁ S.tauIdeal S.tauDivisorList := ⟨hLP, hI, hC, hML, hME⟩
  obtain ⟨hi, hrest⟩ := hL3 hS ff _ _ _ _ hData
  obtain ⟨-, -, -, CS, hK, hCP, -⟩ := hi
  obtain ⟨Sq, hSq⟩ := FieldCriterion.exists_resolutionOutput K F X π hRES hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 _ _ CS hCP
  obtain ⟨-, -, -, hv⟩ := hrest CS hK hCP Sq hSq
  obtain ⟨⟨i, hiI, hiC, hi1, hYl⟩, -⟩ := hv

  obtain ⟨W'', hW''⟩ := hML.1
  have hYo : ∃ W₃ : Model k K, IsOpenSubspace S.tauBlowup W₃ := by
    by_cases hB : ff.residualLocus.Nonempty
    · exact ⟨W'', (hW''.1 hB).2.1⟩
    · exact ⟨ff.Vξ, (hW''.2 (Set.not_nonempty_iff_eq_empty.1 hB)).2⟩
  obtain ⟨W₃, hW₃⟩ := hYo
  refine ⟨⟨S, Sq.coarseSpace Sq.length, FieldCriterion.resolvedList S.second.first.upperRegion S.second.first.list₁ S.tauDivisorList S.tauIdeal Sq, ⟨CS, Sq, hK, hCP, hSq, rfl, rfl⟩, i,
    ⟨hiI, hiC, ?_, hYl⟩⟩, rfl⟩
  intro R hR
  obtain ⟨hRY, R₀, hR₀, hd⟩ := hR
  exact eq_carrier_of_one_mem_of_isOpenIn hW₃ hiI hRY (hi1 R hRY ⟨R₀, hom R₀ hR₀, hd⟩)

theorem listResolutionChoice_isListedPiece_isEffective_preimageModel_eq (hL3 : FieldCriterion.ResolutionForLists K F X π) (hL4 : TauDataAdmissible K F X π (kummerResolutionRel K F X π)) (hD1 : UpperRegionListed K F X π)
    (hS : FoliationSetting K F X π) (ff : FrameData K F X π) (G : ListResolutionChoice (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π) ff) :
    IsListedPiece ff G.resolvedPiece G.resolvedList ∧ DivisorList.IsEffective G.resolvedPiece G.resolvedList ∧
    preimageModel G.resolvedPiece G.blowupChoice.second.first.trivialLocus = G.blowupChoice.second.first.trivialLocus ∧
    G.blowupChoice.second.first.list₁.length ≤ G.resolvedList.length := by
  have hom := mem_invertibleLocus_of_mem_trivialLocus K F X π hL4 hS ff G.blowupChoice
  obtain ⟨hLP, hI, hC, hML, hME, -, -, -⟩ := hL4 hS ff G.blowupChoice
  have hData : FieldCriterion.ListedBlowupData K F X π ff G.blowupChoice.second.first.upperRegion G.blowupChoice.second.first.list₁ G.blowupChoice.tauIdeal G.blowupChoice.tauDivisorList := ⟨hLP, hI, hC, hML, hME⟩
  obtain ⟨CS, Sq, hK, hCP, hSq, hY, hL⟩ := G.isListResolution
  obtain ⟨-, hrest⟩ := hL3 hS ff _ _ _ _ hData
  obtain ⟨hii, hiii, -, -⟩ := hrest CS hK hCP Sq hSq
  have hEff : DivisorList.IsEffective G.blowupChoice.second.first.upperRegion G.blowupChoice.second.first.list₁ := (hD1 hS ff G.blowupChoice.second.first).2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hY, hL]; exact hiii.2.1
  · rw [hY, hL]; exact hiii.2.2 hEff
  · ext R
    constructor
    · rintro ⟨hR, R₀, hR₀, hd⟩
      rw [hY] at hR
      have := (hii.2.2.2.1 R₀ (hom R₀ hR₀)).2 R hR hd
      rw [this]; exact hR₀
    · intro hR
      have h1 := (hii.2.2.2.1 R (hom R hR)).1
      rw [hY]
      exact ⟨h1, R, hR, dominates_refl R⟩
  · rw [hL]
    show G.blowupChoice.second.first.list₁.length ≤ G.blowupChoice.second.first.list₁.length + G.blowupChoice.tauDivisorList.length + Sq.length
    omega

end Main

end Foliation.AllRanks.Global.ListedStructures
