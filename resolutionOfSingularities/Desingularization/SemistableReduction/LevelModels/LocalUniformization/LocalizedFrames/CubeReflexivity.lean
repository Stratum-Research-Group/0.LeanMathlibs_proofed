import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.Domination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

private theorem subalgebra_map_restrictScalars_id {K : Type u} [Field K] [Algebra k K] (S : Subalgebra vk.integer K) :
    S.map ((AlgHom.id k K).restrictScalars vk.integer) = S := by
  have h : (AlgHom.id k K).restrictScalars vk.integer = AlgHom.id vk.integer K :=
    AlgHom.ext fun _ => rfl
  rw [h, Subalgebra.map_id]

theorem isCubeRefl (L : AlgebraicLemmas vk) (_FC : FamilyLemmas vk) : IsCubeRefl vk := by
  intro A ι _ _ v N
  have hB := L.base
  have hV := L.var
  have hX := A.F.var
  refine ⟨fun a => isEmptyElim a, algebraicIndependent_empty_type, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  · ext R'
    simp only [cubeModelSpace, subalgebra_map_restrictScalars_id, Set.range_eq_empty, Set.union_empty, Set.iUnion_of_empty,
      Algebra.adjoin_eq, Set.mem_ofPred_eq]
    constructor
    · intro hR
      refine ⟨R', hR, dominates_refl _, ?_⟩
      rw [normalization_eq_self_of_isNormal hB (NormalizedBlowupUniversalProperty.normal_of_isSeparatedVariety hB hV hX hR)]
      exact hB.self (NormalizedBlowupUniversalProperty.isLocalSubalgebra_of_isSeparatedVariety hB hV hX hR)
    · rintro ⟨R, hR, hd, hs⟩
      rw [normalization_eq_self_of_isNormal hB (NormalizedBlowupUniversalProperty.normal_of_isSeparatedVariety hB hV hX hR)] at hs
      rwa [NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hB hs le_rfl hd]
  · intro R' hR'
    rw [pullbackIdeal_eq_span_image_of_dominates hV hX _ hR' (NormalizedBlowupUniversalProperty.isLocalSubalgebra_of_isSeparatedVariety hB hV hX hR')
      (by rw [subalgebra_map_restrictScalars_id]; exact dominates_refl _)]
    simp only [AlgHom.coe_id, Set.image_id]
    exact (span_eq_self_of_isIdealSheaf hV hX A.F.idl hR').symm
  · refine ⟨(Equiv.sumEmpty (Fin A.j) ι).symm, fun l e f hf => ?_⟩
    simpa [Finset.univ_eq_empty] using hf
  · unfold LiftsFamilies
    rw [List.forall₂_same]
    intro m _ R' _
    have hc : R'.comap ((AlgHom.id k A.K).restrictScalars vk.integer) = R' := by
      ext x
      exact Iff.rfl
    have hI : ∀ p : LocalPresentation vk A.K, ExtendsPresentationFixingVars (AlgHom.id k A.K) v p p := fun p =>
      ⟨⟨rfl, fun a => rfl, ⟨trivial, rfl⟩, fun f d => ⟨trivial, by simp⟩⟩, fun a => isEmptyElim a⟩
    rw [hc]
    exact ⟨fun p hp => ⟨p, hp, hI p⟩, fun p hp => ⟨p, hp, hI p⟩⟩
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
