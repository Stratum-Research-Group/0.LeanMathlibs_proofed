import Desingularization.FunctorialResolution.FlatPullbacks.FlatPreimmersions
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Limits Topology

universe u

namespace Desingularization.FunctorialResolution.FlatPullbacks

theorem flat_preimmersion_stalkMap_isIso : FlatPreimmersionStalkIso.{u} := by
  intro X Y j _ _ x
  have hs : Function.Surjective (j.stalkMap x) := j.stalkMap_surjective x
  have hf : (j.stalkMap x).hom.Flat := Flat.stalkMap j x
  let _ := (j.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (j x)) (X.presheaf.stalk x) := hf
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (j x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (j.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (j x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hi : Function.Injective (j.stalkMap x) :=
    FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (j x)) (X.presheaf.stalk x)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hi, hs⟩

end Desingularization.FunctorialResolution.FlatPullbacks
