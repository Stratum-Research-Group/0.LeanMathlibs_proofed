import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
open AlgebraicGeometry CategoryTheory
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace FunctionFieldModel
variable {k : Type u} [CommRing k] {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of k))

noncomputable def baseToFunctionField : k →+* X.functionField :=
  (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
    (s.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)

noncomputable def modelOfStructureMorphism [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    @FunctionFieldModel X _ k X.functionField _ _ (baseToFunctionField s).toAlgebra :=
  @FunctionFieldModel.mk X _ k X.functionField _ _ (baseToFunctionField s).toAlgebra s inferInstance inferInstance inferInstance
    (RingHom.id _) Function.bijective_id (fun _ => rfl)

end FunctionFieldModel
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
