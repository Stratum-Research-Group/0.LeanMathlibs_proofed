import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.MapToExtensionFieldSpectrum
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer Set
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (hb : Function.Bijective (algebraMap K K'))

theorem mapToExtensionField_mem_image_iff {W : PointSpace k K} {R : Subalgebra k K} :
    mapToExtensionField (K' := K') R ∈ (fun A => mapToExtensionField (K' := K') A) '' W ↔ R ∈ W := mapToExtensionField_injective.mem_set_image

include hb

theorem isCoherentIdeal_mapIdealSheaf_iff {W : PointSpace k K} {J : IdealSheaf k K} :
    IsCoherentIdeal ((fun A => mapToExtensionField (K' := K') A) '' W) (mapIdealSheaf J) ↔ IsCoherentIdeal W J := by
  unfold IsCoherentIdeal
  refine (forall_iff_forall_mapToExtensionField hb).trans (forall_congr' fun A => ?_)
  rw [isNormalAffineChart_mapToExtensionField_iff hb, spec_mapToExtensionField_subset_image_iff]; apply imp_congr_right; intro _; apply imp_congr_right; intro _
  refine (exists_set_iff_exists_image_algebraMap hb).trans (exists_congr fun S => ?_)
  rw [Set.finite_image_iff (algebraMap K K').injective.injOn, coe_mapToExtensionField, image_algebraMap_subset_iff]
  apply and_congr Iff.rfl; apply and_congr Iff.rfl; apply and_congr
  · simp only [Set.exists_mem_image, ne_eq, map_eq_zero]
  · rw [spec_mapToExtensionField, Set.forall_mem_image]; apply forall_congr'; intro R; apply imp_congr_right; intro _
    rw [mapIdealSheaf_apply_mapToExtensionField, spanIn_mapToExtensionField_image, image_algebraMap_inj]

theorem isCosupportedIn_mapIdealSheaf_iff {W : PointSpace k K} {J π : IdealSheaf k K} :
    IsCosupportedIn ((fun A => mapToExtensionField (K' := K') A) '' W) (mapIdealSheaf J) (mapIdealSheaf π) ↔ IsCosupportedIn W J π := by
  unfold IsCosupportedIn; rw [Set.forall_mem_image]
  apply forall_congr'; intro R; apply imp_congr_right; intro _
  rw [mapIdealSheaf_apply_mapToExtensionField, mapIdealSheaf_apply_mapToExtensionField, radicalIn_mapToExtensionField, image_algebraMap_subset_iff]

theorem normalizedBlowup_mapIdealSheaf (W : PointSpace k K) (J : IdealSheaf k K) :
    normalizedBlowup ((fun A => mapToExtensionField (K' := K') A) '' W) (mapIdealSheaf J) = (fun A => mapToExtensionField (K' := K') A) '' normalizedBlowup W J := by
  ext R'
  obtain ⟨R₁, rfl⟩ := exists_mapToExtensionField_eq hb R'
  rw [mapToExtensionField_mem_image_iff]
  constructor
  · rintro ⟨_, ⟨R, hR, rfl⟩, j', hj', hj0, A', rfl, hspec, hd⟩
    rw [mapIdealSheaf_apply_mapToExtensionField] at hj'; obtain ⟨j, hj, rfl⟩ := hj'
    rw [mapIdealSheaf_apply_mapToExtensionField, mapToExtensionField_union_image_div, adjoin_image_algebraMap, normalization_mapToExtensionField hb, mapToExtensionField_mem_spec_iff] at hspec
    exact ⟨R, hR, j, hj, fun h => hj0 (by rw [h, map_zero]), _, rfl, hspec, dominates_mapToExtensionField_iff.1 hd⟩
  · rintro ⟨R, hR, j, hj, hj0, A, rfl, hspec, hd⟩
    refine ⟨_, ⟨R, hR, rfl⟩, algebraMap K K' j, by rw [mapIdealSheaf_apply_mapToExtensionField]; exact ⟨j, hj, rfl⟩,
      (map_ne_zero _).2 hj0, _, rfl, ?_, dominates_mapToExtensionField_iff.2 hd⟩
    rw [mapIdealSheaf_apply_mapToExtensionField, mapToExtensionField_union_image_div, adjoin_image_algebraMap, normalization_mapToExtensionField hb, mapToExtensionField_mem_spec_iff]; exact hspec

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence
