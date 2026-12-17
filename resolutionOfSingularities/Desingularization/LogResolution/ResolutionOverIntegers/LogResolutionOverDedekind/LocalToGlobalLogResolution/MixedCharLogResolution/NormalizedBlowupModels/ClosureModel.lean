import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.ClosureModelFunctionField
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

namespace ClosureModel

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
variable {S Y : Scheme.{u}} [IsIntegral S] [IsIntegral Y] (M : FunctionFieldModel S k K) (ι : Y ⟶ S) [IsClosedImmersion ι]
variable {ρ : M.point (ι.base (genericPoint Y)) →ₐ[k] KH} (hρ : IsResidueMap _ ρ)

theorem point_le_point_genericPoint (y : Y) : M.point (ι.base y) ≤ M.point (ι.base (genericPoint Y)) :=
  point_le_of_specializes M (genericPoint_specializes ι y)

theorem stalkToField_mem_point_genericPoint (y : Y) (a : S.presheaf.stalk (ι.base y)) : stalkToField M (ι.base y) a ∈ M.point (ι.base (genericPoint Y)) :=
  point_le_point_genericPoint M ι y ((FunctionFieldModels.PullbackIdeal.mem_point_iff M).2 ⟨a, rfl⟩)

theorem stalkToField_closureModel (y : Y) (a : S.presheaf.stalk (ι.base y)) :
    stalkToField (closureModel M ι hρ) y ((ι.stalkMap y).hom a) = ρ ⟨stalkToField M (ι.base y) a, stalkToField_mem_point_genericPoint M ι y a⟩ := by
  have h := functionFieldHom_stalkMap M ι hρ y a
  rw [stalkToResidueField_apply] at h
  refine Eq.trans h ?_
  congr 1
  exact Subtype.ext (stalkToField_stalkSpecializes M (genericPoint_specializes ι y) a)

theorem point_closureModel (y : Y) : (closureModel M ι hρ).point y = residueSubalgebra _ ρ (M.point (ι.base y)) := by
  ext t
  rw [FunctionFieldModels.PullbackIdeal.mem_point_iff, mem_residueSubalgebra]
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨a, rfl⟩ := ι.stalkMap_surjective y s
    exact ⟨_, (FunctionFieldModels.PullbackIdeal.mem_point_iff M).2 ⟨a, rfl⟩, (stalkToField_closureModel M ι hρ y a).symm⟩
  · rintro ⟨a', ha', rfl⟩
    obtain ⟨a, ha⟩ := (FunctionFieldModels.PullbackIdeal.mem_point_iff M).1 ha'
    refine ⟨(ι.stalkMap y).hom a, (stalkToField_closureModel M ι hρ y a).trans ?_⟩
    congr 1
    exact Subtype.ext ha

theorem exists_base_eq_of_point_le {z : S} (h : M.point z ≤ M.point (ι.base (genericPoint Y))) : ∃ y, ι.base y = z := by
  have h1 : z ∈ closure {ι.base (genericPoint Y)} := specializes_iff_mem_closure.1 (specializes_of_point_le M h)
  rwa [← range_eq_closure_genericPoint ι] at h1

theorem pointSpace_closureModel_of_isIntegrallyClosed (hN : ∀ z, IsIntegrallyClosed (M.point z)) :
    (closureModel M ι hρ).pointSpace = componentClosure M.pointSpace (M.point (ι.base (genericPoint Y))) ρ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨U, hU, hyU⟩ := FunctionFieldModels.AffineSectionSubalgebra.exists_isAffineOpen_mem (ι.base y)
    have hxU : ι.base (genericPoint Y) ∈ U := (genericPoint_specializes ι y).mem_open U.isOpen hyU
    refine ⟨FunctionFieldModels.AffineSectionSubalgebra.sectionImageSubalgebra M U (FunctionFieldModels.AffineSectionSubalgebra.genericPoint_mem_of_mem hyU), FunctionFieldModels.AffineSectionSubalgebra.isNormalAffineChart_sectionImageSubalgebra M hN hU _, ?_, FunctionFieldModels.AffineSectionSubalgebra.sectionImageSubalgebra_le_point M U _ hxU, ?_⟩
    · intro R hR
      obtain ⟨w, -, rfl⟩ := FunctionFieldModels.AffineSectionSubalgebra.exists_mem_eq_point_of_mem_spec M hU _ R hR
      exact ⟨w, rfl⟩
    · rw [point_closureModel]
      exact residueSubalgebra_mem_spec ρ (FunctionFieldModels.AffineSectionSubalgebra.point_mem_spec_sectionImageSubalgebra M hU _ hyU) (point_le_point_genericPoint M ι y)
  · rintro T ⟨A, -, hAW, hAO, hT⟩
    obtain ⟨R, hRA, hRO, rfl⟩ := exists_mem_spec_residueSubalgebra_eq hρ hAO hT
    obtain ⟨z, rfl⟩ := hAW hRA
    obtain ⟨y, rfl⟩ := exists_base_eq_of_point_le M ι hRO
    exact ⟨y, point_closureModel M ι hρ y⟩

theorem idealOfSheaf_closureModel_comap (I : S.IdealSheafData) (y : Y) :
    (closureModel M ι hρ).idealOfSheaf (I.comap ι) ((closureModel M ι hρ).point y) =
      pullbackAlong M.pointSpace (M.point (ι.base (genericPoint Y))) ρ (M.idealOfSheaf I) ((closureModel M ι hρ).point y) := by
  rw [FunctionFieldModels.PullbackIdeal.idealOfSheaf_point, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkVanishingIdeal.stalkIdeal_comap, Ideal.map, FunctionFieldModels.PullbackIdeal.image_span_eq_spanIn, Set.image_image]
  unfold pullbackAlong
  congr 1
  ext t
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨stalkToField M (ι.base y) a, stalkToField_mem_point_genericPoint M ι y a⟩, M.point (ι.base y), ⟨_, rfl⟩, point_le_point_genericPoint M ι y, ?_, ?_, stalkToField_closureModel M ι hρ y a⟩
    · rw [FunctionFieldModels.PullbackIdeal.idealOfSheaf_point]
      exact ⟨a, ha, rfl⟩
    · intro w hw
      rw [point_closureModel]
      exact (mem_residueSubalgebra ρ).2 ⟨w, hw, rfl⟩
  · rintro ⟨x', _, ⟨z, rfl⟩, hle, hmem, hall, rfl⟩
    obtain ⟨y', rfl⟩ := exists_base_eq_of_point_le M ι hle
    have h1 : (closureModel M ι hρ).point y' ≤ (closureModel M ι hρ).point y := by
      intro t ht
      rw [point_closureModel] at ht
      obtain ⟨w, hw, rfl⟩ := (mem_residueSubalgebra ρ).1 ht
      exact hall w hw
    have h2 : ι.base y ⤳ ι.base y' := ι.base.hom.map_specializes (specializes_of_point_le _ h1)
    have h3 := idealOfSheaf_point_subset_of_specializes M I h2 hmem
    rw [FunctionFieldModels.PullbackIdeal.idealOfSheaf_point] at h3
    obtain ⟨a, ha, e⟩ := h3
    refine ⟨a, ha, (stalkToField_closureModel M ι hρ y a).trans ?_⟩
    congr 1
    exact Subtype.ext e

end ClosureModel

theorem existsClosureModelOfIntegrallyClosed_of_specAxioms (k : Type u) [CommRing k] [IsNoetherianRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) : ExistsClosureModelOfIntegrallyClosed k := by
  intro K _ _ S _ M hN x KH _ _ ρ hρ
  obtain ⟨Y, hY, ι, hι, rfl⟩ := ClosureModel.exists_isClosedImmersion_genericPoint_eq S x
  exact ⟨Y, hY, ι, ClosureModel.closureModel M ι hρ, hι, ClosureModel.range_eq_closure_genericPoint ι, ClosureModel.pointSpace_closureModel_of_isIntegrallyClosed M ι hρ hN,
    fun y => ⟨ClosureModel.point_le_point_genericPoint M ι y, ClosureModel.point_closureModel M ι hρ y⟩, ClosureModel.idealOfSheaf_closureModel_comap M ι hρ⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
