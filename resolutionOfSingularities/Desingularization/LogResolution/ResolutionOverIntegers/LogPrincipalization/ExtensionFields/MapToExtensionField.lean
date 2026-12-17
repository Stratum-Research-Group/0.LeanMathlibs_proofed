import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.ExtensionFieldTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer Set
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def mapIdealSheaf (J : IdealSheaf k K) : IdealSheaf k K' := fun R' => algebraMap K K' '' J (comapBase (K := K) R')

theorem mapIdealSheaf_apply_mapToExtensionField (J : IdealSheaf k K) (R : Subalgebra k K) :
    mapIdealSheaf (K' := K') J (mapToExtensionField R) = algebraMap K K' '' J R := by
  unfold mapIdealSheaf
  rw [comapBase_mapToExtensionField]

theorem coe_mapToExtensionField (A : Subalgebra k K) : ((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') = algebraMap K K' '' A := by
  ext y
  rw [SetLike.mem_coe, mem_mapToExtensionField]
  rfl

theorem mapToExtensionField_le_mapToExtensionField_iff {A B : Subalgebra k K} : mapToExtensionField (K' := K') A ≤ mapToExtensionField B ↔ A ≤ B := by
  rw [mapToExtensionField_le_iff, comapBase_mapToExtensionField]

theorem mapToExtensionField_inj {A B : Subalgebra k K} : mapToExtensionField (K' := K') A = mapToExtensionField B ↔ A = B := by
  constructor
  · intro h
    rw [← comapBase_mapToExtensionField (K' := K') A, h, comapBase_mapToExtensionField]
  · rintro rfl
    rfl

theorem mapToExtensionField_injective : Function.Injective (fun A : Subalgebra k K => mapToExtensionField (K' := K') A) :=
  fun _ _ h => mapToExtensionField_inj.1 h

theorem image_algebraMap_subset_iff {S T : Set K} : algebraMap K K' '' S ⊆ algebraMap K K' '' T ↔ S ⊆ T :=
  Set.image_subset_image_iff (algebraMap K K').injective

theorem image_algebraMap_inj {S T : Set K} : algebraMap K K' '' S = algebraMap K K' '' T ↔ S = T :=
  (Set.image_injective.2 (algebraMap K K').injective).eq_iff

theorem algebraMap_mem_image_iff {S : Set K} {x : K} : algebraMap K K' x ∈ algebraMap K K' '' S ↔ x ∈ S :=
  (algebraMap K K').injective.mem_set_image

theorem nonUnitsIn_mapToExtensionField (A : Subalgebra k K) : nonUnitsIn (mapToExtensionField (K' := K') A) = algebraMap K K' '' nonUnitsIn A := by
  ext y
  constructor
  · rintro ⟨hy, hu⟩
    obtain ⟨x, hx, rfl⟩ := mem_mapToExtensionField.1 hy
    exact ⟨x, ⟨hx, fun h => hu (isUnitIn_mapToExtensionField_algebraMap_iff.2 h)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hu⟩, rfl⟩
    exact ⟨algebraMap_mem_mapToExtensionField_iff.2 hx, fun h => hu (isUnitIn_mapToExtensionField_algebraMap_iff.1 h)⟩

theorem dominates_mapToExtensionField_iff {R' R : Subalgebra k K} : Dominates (mapToExtensionField (K' := K') R') (mapToExtensionField R) ↔ Dominates R' R := by
  unfold Dominates
  rw [mapToExtensionField_le_mapToExtensionField_iff, nonUnitsIn_mapToExtensionField, nonUnitsIn_mapToExtensionField, image_algebraMap_subset_iff]

theorem adjoin_image_algebraMap (S : Set K) :
    Algebra.adjoin k (algebraMap K K' '' S) = mapToExtensionField (K' := K') (Algebra.adjoin k S) := by
  have h := Algebra.adjoin_image k (IsScalarTower.toAlgHom k K K') S
  rw [IsScalarTower.coe_toAlgHom'] at h
  exact h

noncomputable def equivMapToExtensionField (A : Subalgebra k K) : A ≃ₐ[k] mapToExtensionField (K' := K') A :=
  Subalgebra.equivMapOfInjective A (IsScalarTower.toAlgHom k K K') (algebraMap K K').injective

theorem equivMapToExtensionField_apply (A : Subalgebra k K) (a : A) : ((equivMapToExtensionField (K' := K') A a : mapToExtensionField (K' := K') A) : K') =
    algebraMap K K' (a : K) := rfl

theorem isIntegral_mapToExtensionField_of_isIntegral {A : Subalgebra k K} {x : K} (h : IsIntegral A x) :
    IsIntegral (mapToExtensionField (K' := K') A) (algebraMap K K' x) :=
  IsIntegral.map_of_comp_eq (equivMapToExtensionField (K' := K') A).toRingEquiv.toRingHom (algebraMap K K') (by ext a; rfl) h

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (hb : Function.Bijective (algebraMap K K'))
include hb

theorem exists_mapToExtensionField_eq (R' : Subalgebra k K') : ∃ R : Subalgebra k K, mapToExtensionField (K' := K') R = R' :=
  ⟨comapBase R', mapToExtensionField_comapBase hb.2 R'⟩

theorem forall_iff_forall_mapToExtensionField {P : Subalgebra k K' → Prop} : (∀ R', P R') ↔ ∀ R : Subalgebra k K, P (mapToExtensionField R) := by
  constructor
  · intro h R
    exact h _
  · intro h R'
    obtain ⟨R, rfl⟩ := exists_mapToExtensionField_eq hb R'
    exact h R

theorem mem_image_algebraMap_iff {S : Set K} {y : K'} : y ∈ algebraMap K K' '' S ↔ invAlgebraMap hb y ∈ S := by
  conv_lhs => rw [← algebraMap_invAlgebraMap hb y]
  exact algebraMap_mem_image_iff

theorem isLocalSubalgebra_mapToExtensionField_iff {R : Subalgebra k K} : IsLocalSubalgebra (mapToExtensionField (K' := K') R) ↔ IsLocalSubalgebra R := by
  unfold IsLocalSubalgebra
  constructor
  · intro h x hx
    have h2 := h _ (algebraMap_mem_mapToExtensionField_iff.2 hx)
    rwa [isUnitIn_mapToExtensionField_algebraMap_iff, ← map_one (algebraMap K K'), ← map_sub, isUnitIn_mapToExtensionField_algebraMap_iff] at h2
  · intro h y hy
    rw [← algebraMap_invAlgebraMap hb y] at hy ⊢
    rw [algebraMap_mem_mapToExtensionField_iff] at hy
    rw [isUnitIn_mapToExtensionField_algebraMap_iff, ← map_one (algebraMap K K'), ← map_sub, isUnitIn_mapToExtensionField_algebraMap_iff]
    exact h _ hy

theorem isIntegral_mapToExtensionField_iff {A : Subalgebra k K} {x : K} :
    IsIntegral (mapToExtensionField (K' := K') A) (algebraMap K K' x) ↔ IsIntegral A x := by
  refine ⟨fun h => ?_, isIntegral_mapToExtensionField_of_isIntegral⟩
  have h2 := IsIntegral.map_of_comp_eq (equivMapToExtensionField (K' := K') A).symm.toRingEquiv.toRingHom
    (RingEquiv.ofBijective (algebraMap K K') hb).symm.toRingHom (by
      ext a
      obtain ⟨b, rfl⟩ := (equivMapToExtensionField (K' := K') A).surjective a
      change ((((equivMapToExtensionField (K' := K') A).symm (equivMapToExtensionField (K' := K') A b)) : A) : K) =
        invAlgebraMap hb ((equivMapToExtensionField (K' := K') A b : mapToExtensionField (K' := K') A) : K')
      rw [AlgEquiv.symm_apply_apply, equivMapToExtensionField_apply, invAlgebraMap_algebraMap]) h
  change IsIntegral A (invAlgebraMap hb (algebraMap K K' x)) at h2
  rwa [invAlgebraMap_algebraMap] at h2

theorem setOf_isIntegral_mapToExtensionField {A : Subalgebra k K} :
    {y : K' | IsIntegral (mapToExtensionField (K' := K') A) y} = algebraMap K K' '' {x | IsIntegral A x} := by
  ext y
  rw [mem_image_algebraMap_iff hb, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← isIntegral_mapToExtensionField_iff hb, ExtensionFieldTransfer.algebraMap_invAlgebraMap]

theorem normalization_mapToExtensionField (A : Subalgebra k K) :
    ToricExtension.normalization (mapToExtensionField (K' := K') A) = mapToExtensionField (ToricExtension.normalization A) := by
  unfold ToricExtension.normalization
  rw [setOf_isIntegral_mapToExtensionField hb, adjoin_image_algebraMap]

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence
