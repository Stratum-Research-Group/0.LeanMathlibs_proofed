import Desingularization.SemistableReduction.LocalDominatingModels.CubeOfEmpty
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FamilyResults
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes.IsCubeOfComp
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.cubeOfEmpty (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (_hFamilyResults : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeOfEmpty k := by
  intro A ι _ _ v N
  have hB := L.base
  have hV := L.var
  have hX := A.F.var
  refine ⟨fun a => isEmptyElim a, algebraicIndependent_empty_type, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]; intro x _
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  · ext R'
    simp only [cubeExtensionSpace, Subalgebra.map_id, Set.range_eq_empty, Set.union_empty, Set.iUnion_of_empty,
      Algebra.adjoin_eq, Set.mem_ofPred_eq]
    constructor
    · intro hR
      refine ⟨R', hR, dominates_refl _, ?_⟩
      rw [normalization_eq_self_of_isNormal hB (NormalizedBlowupProperties.isNormal_of_mem_variety hB hV hX hR)]
      exact hB.self (NormalizedBlowupProperties.isLocalSubalgebra_of_mem_variety hB hV hX hR)
    · rintro ⟨R, hR, hd, hs⟩
      rw [normalization_eq_self_of_isNormal hB (NormalizedBlowupProperties.isNormal_of_mem_variety hB hV hX hR)] at hs
      rwa [NormalizedBlowupChartDescription.eq_of_mem_spec_of_dominates hB hs le_rfl hd]
  · intro R' hR'
    rw [pullAlong_eq_spanIn_image hV hX _ hR' (NormalizedBlowupProperties.isLocalSubalgebra_of_mem_variety hB hV hX hR') (by rw [Subalgebra.map_id]; exact dominates_refl _)]
    simp only [AlgHom.coe_id, Set.image_id]
    exact (Desingularization.SemistableReduction.Cubes.IsCubeOfComp.spanIn_eq_self_of_isCoherentIdeal hV hX A.F.idl hR').symm
  · refine ⟨(Equiv.sumEmpty (Fin A.j) ι).symm, fun l e f hf => ?_⟩
    simpa [Finset.univ_eq_empty] using hf
  · unfold LiftsChain
    rw [List.forall₂_same]
    intro m _ R' _
    have hc : R'.comap (AlgHom.id k A.K) = R' := by ext x; exact Iff.rfl
    have hI : ∀ p : LocalPresentation k A.K, InducesFixing (AlgHom.id k A.K) v p p := fun p =>
      ⟨⟨rfl, fun a => rfl, ⟨trivial, rfl⟩, fun f d => ⟨trivial, by simp⟩⟩, fun a => isEmptyElim a⟩
    rw [hc]
    exact ⟨fun p hp => ⟨p, hp, hI p⟩, fun p hp => ⟨p, hp, hI p⟩⟩
end Desingularization.SemistableReduction.Cubes
