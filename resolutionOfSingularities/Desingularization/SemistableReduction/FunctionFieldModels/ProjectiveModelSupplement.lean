import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModel
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
namespace DegreeZeroModels
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k] (N : ℕ)

variable {k N}

section
variable {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of k))

noncomputable def baseFieldToFunctionField : k →+* X.functionField :=
  (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
    (s.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)

noncomputable def modelOfMorphismToSpec [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    @FunctionFieldModel X _ k X.functionField _ _ (baseFieldToFunctionField s).toAlgebra :=
  @FunctionFieldModel.mk X _ k X.functionField _ _ (baseFieldToFunctionField s).toAlgebra s inferInstance inferInstance inferInstance
    (RingHom.id _) Function.bijective_id (fun _ => rfl)
end

end DegreeZeroModels
end Desingularization.SemistableReduction.SchemeModels

