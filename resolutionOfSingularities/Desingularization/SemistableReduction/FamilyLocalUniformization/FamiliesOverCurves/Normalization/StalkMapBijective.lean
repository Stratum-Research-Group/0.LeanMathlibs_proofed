import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

theorem stalkMapBijectiveOfFlatPreimmersion : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.StalkMapBijectiveOfFlatPreimmersion.{u} := by
  intro P Y φ _ _ x
  refine ⟨?_, φ.stalkMap_surjective x⟩
  let _ : Algebra (Y.presheaf.stalk (φ x)) (P.presheaf.stalk x) := (φ.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (φ x)) (P.presheaf.stalk x) := Flat.stalkMap φ x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (φ x)) (P.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (φ.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (φ x)) (P.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (φ x)) (P.presheaf.stalk x)

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
