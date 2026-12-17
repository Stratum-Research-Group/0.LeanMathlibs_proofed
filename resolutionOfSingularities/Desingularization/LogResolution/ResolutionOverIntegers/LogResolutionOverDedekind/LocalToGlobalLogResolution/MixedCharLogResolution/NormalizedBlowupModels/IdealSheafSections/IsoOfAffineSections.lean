import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
open CategoryTheory AlgebraicGeometry

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel

set_option backward.isDefEq.respectTransparency false in
theorem isIso_of_isIso_app_of_isAffineOpen {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (h : ∀ U : Y.Opens, IsAffineOpen U → IsIso (f.app U)) : IsIso f := by
  rw [← MorphismProperty.isomorphisms.iff,
    HasAffineProperty.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (Q := fun X _ f _ ↦ IsAffine X ∧ IsIso f.appTop)
      (fun U : Y.affineOpens => U) (iSup_affineOpens_eq_top Y)]
  intro U
  refine ⟨IsAffineHom.isAffine_preimage _ U.2, ?_⟩
  rw [morphismRestrict_appTop]
  have hW : IsAffineOpen ((U : Y.Opens).ι ''ᵁ ⊤) := by
    rw [Scheme.Opens.ι_image_top]
    exact U.2
  have := h _ hW
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem isIso_restrict_of_bijective_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (V : Y.Opens)
    (h : ∀ U : Y.Opens, IsAffineOpen U → U ≤ V → Function.Bijective (f.app U)) :
    IsIso (f ∣_ V) := by
  have : IsAffineHom (f ∣_ V) := IsZariskiLocalAtTarget.restrict (P := @IsAffineHom) ‹_› V
  apply isIso_of_isIso_app_of_isAffineOpen
  intro W hW
  rw [morphismRestrict_app]
  have : IsIso (f.app (V.ι ''ᵁ W)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (h _ (hW.image_of_isOpenImmersion V.ι) (Scheme.Opens.ι_image_le V W))
  rw [eqToHom_op]
  infer_instance

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
