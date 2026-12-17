import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (U0 : Y.Opens) (hx : f.base x ∈ U0) :
    Γ(Y, U0) →+* X.presheaf.stalk x :=
  (Y.presheaf.germ U0 (f.base x) hx ≫ f.stalkMap x).hom

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.stalkMatrix {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (U0 : Y.Opens) (hx : f.base x ∈ U0) {M n : ℕ}
    (AA : Matrix (Fin M) (Fin n) Γ(Y, U0)) : Matrix (Fin M) (Fin n) (X.presheaf.stalk x) :=
  AA.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.sectionsToStalk f x U0 hx)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.StalkMatrices
