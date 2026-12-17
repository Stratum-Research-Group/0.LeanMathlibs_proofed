import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.PullbackIdealSheaf
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart

universe u

def LogCoordinatesAscendToPolynomialChart (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : Prop :=
  ∀ (Kb K : Type u) [Field Kb] [Algebra κ Kb] [Field K] [Algebra κ K] {N : ℕ} (ι : Kb →ₐ[κ] K) (β : Fin N → K),
    AlgebraicIndependent ι.fieldRange β → IntermediateField.adjoin κ (Set.range ι ∪ Set.range β) = ⊤ →
    ∀ (A : Subalgebra κ Kb) (h : K) (R' : Subalgebra κ K) (πR : Set Kb), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A →
    h ∈ Algebra.adjoin κ ((ι '' (A : Set Kb)) ∪ Set.range β) → h ≠ 0 → R' ∈ spec (productChart ι β A h) →
    (1 : Kb) ∈ πR → LogCoordinates (R'.comap ι) πR → Nonempty (LogCoordinates R' (spanIn R' (ι '' πR)))

theorem productChartsFormBoundaryVariety_of_logCoordinatesAscend (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] (hReg : LogCoordinatesAscendToPolynomialChart κ) : ProductChartsFormBoundaryVariety κ := by
  intro Kb K _ _ _ _ j N F ι β w S hind hgen hne hS
  have hB := subalgebraSpec_properties κ
  have hG := homogeneousDecomposition_of_spec κ hB
  have hV := varietyProperties_of_subalgebraSpecProperties κ hB hG
  have hI := idealSheafProperties (k := κ) hB hG hV
  set X' : BirationalSpace κ K := ⋃ Ah ∈ S, spec (productChart ι β Ah.1 Ah.2) with hX'
  have hmem : ∀ R' ∈ X', ∃ Ah ∈ S, R' ∈ spec (productChart ι β Ah.1 Ah.2) := by
    intro R' hR'
    simpa [hX'] using hR'
  have hsub : ∀ Ah ∈ S, spec (productChart ι β Ah.1 Ah.2) ⊆ X' := fun Ah hAh R' hR' => by
    rw [hX']
    exact Set.mem_biUnion (x := Ah) hAh hR'
  have hch : ∀ Ah ∈ S, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (productChart ι β Ah.1 Ah.2) := fun Ah hAh =>
    (isAffineChart_productChart_and_spec_eq ι β hind hgen Ah.1 (hS Ah hAh).1 Ah.2 (hS Ah hAh).2.2.2.2.1 (hS Ah hAh).2.2.2.1).1
  have hcomap : ∀ Ah ∈ S, ∀ R' ∈ spec (productChart ι β Ah.1 Ah.2), R'.comap ι ∈ F.X :=
    fun Ah hAh R' hR' =>
      (hS Ah hAh).2.2.1 (comap_mem_spec_of_mem_spec_productChart ι β hind Ah.1 (hS Ah hAh).2.2.2.2.1 (hS Ah hAh).2.2.2.1 hR')
  have hwt : ∀ Ah ∈ S, Ah.2 ∈ weightComponent ι β F.G w 0 := by
    intro Ah hAh
    obtain ⟨P, hP, hPw⟩ := (hS Ah hAh).2.2.2.2.2
    rw [← hP, ← evalVars_apply]
    refine evalVars_mem_weightComponent ι β fun d => ?_
    by_cases hd : d ∈ P.support
    · obtain ⟨l, hl, hl0⟩ := hPw d hd
      have hl' : l = 0 - monomialWeight w d := eq_sub_of_add_eq hl0
      rw [← hl']
      exact hl
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      exact zero_mem _
  have hvar : IsNormalSeparatedVariety X' := by
    refine ⟨⟨(fun Ah => productChart ι β Ah.1 Ah.2) '' (S : Set (Subalgebra κ Kb × K)),
      S.finite_toSet.image _, (Finset.coe_nonempty.2 hne).image _, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨Ah, hAh, rfl⟩
      exact hch Ah hAh
    · rw [hX', Set.biUnion_image]
      rfl
    · intro R₁ hR₁ R₂ hR₂ O hO d₁ d₂
      obtain ⟨A₁, hA₁, hR₁'⟩ := hmem R₁ hR₁
      obtain ⟨A₂, hA₂, hR₂'⟩ := hmem R₂ hR₂
      exact eq_of_dominates_of_mem_spec_productChart ι β hind hgen F (hS A₁ hA₁).1 (hS A₂ hA₂).1 (hS A₁ hA₁).2.2.1 (hS A₂ hA₂).2.2.1
        (hS A₁ hA₁).2.2.2.2.1 (hS A₂ hA₂).2.2.2.2.1 (hS A₁ hA₁).2.2.2.1 (hS A₂ hA₂).2.2.2.1
        hR₁' hR₂' hO d₁ d₂
  refine ⟨TorusVarietyWithBoundary.mk X' (weightedGrading ι β hind hgen F.G w) (pullbackIdealSheaf ι F.π) hvar ?_ ?_ ?_ ?_, rfl,
    fun l f hf => map_mem_weightComponent ι β w hf, fun b => var_mem_weightComponent ι β F.G w b, ?_, ?_⟩
  · intro R' hR'
    obtain ⟨Ah, hAh, hR'⟩ := hmem R' hR'
    exact ⟨_, hch Ah hAh, isGradedSubalgebra_productChart ι β hind hgen F.G w (hS Ah hAh).2.1 (hwt Ah hAh), hR',
      hsub Ah hAh⟩
  · refine hI.loc fun R' hR' => ?_
    obtain ⟨Ah, hAh, hR'⟩ := hmem R' hR'
    obtain ⟨T, -, hTA, ⟨f, hfT, hf0⟩, hT⟩ := F.idl Ah.1 (hS Ah hAh).1 (hS Ah hAh).2.2.1
    exact ⟨_, ι '' T, hch Ah hAh, hR',
      pullbackIdealSheaf_isGeneratedOn ι β hind F.π (hS Ah hAh).2.2.2.2.1 (hS Ah hAh).2.2.2.1 hTA hT,
      ι f, ⟨f, hfT, rfl⟩, by simpa using hf0⟩
  · refine hI.inv_loc fun R' hR' => ?_
    obtain ⟨Ah, hAh, hR'⟩ := hmem R' hR'
    obtain ⟨T, hTA, hTh, hT⟩ := F.πinv Ah.1 (hS Ah hAh).1 (hS Ah hAh).2.1 (hS Ah hAh).2.2.1
    refine ⟨_, ι '' T, hch Ah hAh,
      isGradedSubalgebra_productChart ι β hind hgen F.G w (hS Ah hAh).2.1 (hwt Ah hAh), hR',
      pullbackIdealSheaf_isGeneratedOn ι β hind F.π (hS Ah hAh).2.2.2.2.1 (hS Ah hAh).2.2.2.1 hTA hT, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨l, hl⟩ := hTh f hf
    exact ⟨l, map_mem_weightComponent ι β w hl⟩
  · intro R' hR' h1
    obtain ⟨Ah, hAh, hR'⟩ := hmem R' hR'
    obtain ⟨T, -, hTA, -, hT⟩ := F.idl Ah.1 (hS Ah hAh).1 (hS Ah hAh).2.2.1
    have h1' := one_mem_comap_of_one_mem_pullbackIdealSheaf ι β hind F.π (hS Ah hAh).2.2.2.2.1 (hS Ah hAh).2.2.2.1 hTA hT hR' h1
    obtain ⟨C⟩ := F.reg _ (hcomap Ah hAh R' hR') h1'
    exact hReg Kb K ι β hind hgen Ah.1 Ah.2 R' (F.π (R'.comap ι)) (hS Ah hAh).1
      (hS Ah hAh).2.2.2.2.1 (hS Ah hAh).2.2.2.1 hR' h1' C
  · intro R' hR'
    obtain ⟨Ah, hAh, hR'⟩ := hmem R' hR'
    exact ⟨hcomap Ah hAh R' hR', rfl⟩
  · intro hP R' hR'
    obtain ⟨Ah, hAh, hR'⟩ := hmem R' hR'
    obtain ⟨g, hg⟩ := hP _ (hcomap Ah hAh R' hR')
    exact ⟨ι g, pullbackIdealSheaf_eq_spanIn_singleton ι F.π R' hg⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
