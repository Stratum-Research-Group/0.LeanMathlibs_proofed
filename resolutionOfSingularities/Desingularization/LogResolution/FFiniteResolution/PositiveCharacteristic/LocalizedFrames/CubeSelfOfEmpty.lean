import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DominatesMapComap
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeCancellation
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isCubeSelfOfEmpty_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (_FC : FamilyHypotheses k) : IsCubeSelfOfEmpty k := by
  intro A ι _ _ v N
  have hB := L.base
  have hV := L.var
  have hX := A.F.var
  refine ⟨fun a => isEmptyElim a, algebraicIndependent_empty_type, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  · ext R'
    simp only [monomialCube, Subalgebra.map_id, Set.range_eq_empty, Set.union_empty, Set.iUnion_of_empty,
      Algebra.adjoin_eq, Set.mem_ofPred_eq]
    constructor
    · intro hR
      refine ⟨R', hR, dominates_refl _, ?_⟩
      rw [normalization_eq_self_of_isNormal hB (NormalizedBlowupUniversalProperties.normal_of_mem hB hV hX hR)]
      exact hB.self (NormalizedBlowupUniversalProperties.isLocalSubalgebra_of_mem hB hV hX hR)
    · rintro ⟨R, hR, hd, hs⟩
      rw [normalization_eq_self_of_isNormal hB (NormalizedBlowupUniversalProperties.normal_of_mem hB hV hX hR)] at hs
      rwa [NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hB hs le_rfl hd]
  · intro R' hR'
    rw [pullbackIdeal_eq_spanIn_image hV hX _ hR' (NormalizedBlowupUniversalProperties.isLocalSubalgebra_of_mem hB hV hX hR')
      (by rw [Subalgebra.map_id]; exact dominates_refl _)]
    simp only [AlgHom.coe_id, Set.image_id]
    exact (spanIn_eq_of_isCoherentIdeal hV hX A.F.idl hR').symm
  · refine ⟨(Equiv.sumEmpty (Fin A.j) ι).symm, fun l e f hf => ?_⟩
    simpa [Finset.univ_eq_empty] using hf
  · unfold LiftsFamilies
    rw [List.forall₂_same]
    intro m _ R' _
    have hc : R'.comap (AlgHom.id k A.K) = R' := by
      ext x
      exact Iff.rfl
    have hI : ∀ p : LocalPresentation k A.K, InducesFixingVariables (AlgHom.id k A.K) v p p := fun p =>
      ⟨⟨rfl, fun a => rfl, ⟨trivial, rfl⟩, fun f d => ⟨trivial, by simp⟩⟩, fun a => isEmptyElim a⟩
    rw [hc]
    exact ⟨fun p hp => ⟨p, hp, hI p⟩, fun p hp => ⟨p, hp, hI p⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
