import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SliceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ (U : X.Opens)), (I.ideal U).map (X.presheaf.germ U.1 x hx).hom

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.FiberComapDeterminedByStalkIdeals : Prop :=
  ∀ (Xy Y : Scheme.{u}) (Py : Xy ⟶ Y), UniversallyClosed Py → ∀ (J1 J2 : Xy.IdealSheafData) (y : Y),
    (∀ x : Xy, Py x = y → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J1 x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J2 x) →
    J1.comap (pullback.fst Py (Y.fromSpecStalk y)) = J2.comap (pullback.fst Py (Y.fromSpecStalk y))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealsAgreeModuloSliceEquation : Prop :=
  ∀ (Xy Y Y' : Scheme.{u}) (Py : Xy ⟶ Y) (ι : Y' ⟶ Y) (y' : Y') (f : Γ(Y, ⊤)) (J1 J2 : Xy.IdealSheafData),
    Function.Surjective (ι.stalkMap y').hom →
    RingHom.ker (ι.stalkMap y').hom = Ideal.span {(Y.presheaf.germ ⊤ (ι y') trivial).hom f} →
    J1.comap (pullback.fst Py (Y'.fromSpecStalk y' ≫ ι)) =
      J2.comap (pullback.fst Py (Y'.fromSpecStalk y' ≫ ι)) →
    ∀ x : Xy, Py x = ι y' →
      (Xy.presheaf.germ ⊤ x trivial).hom (Py.appTop f) ∈ IsLocalRing.maximalIdeal (Xy.presheaf.stalk x) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J1 x ⊔ Ideal.span {(Xy.presheaf.germ ⊤ x trivial).hom (Py.appTop f)} =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J2 x ⊔ Ideal.span {(Xy.presheaf.germ ⊤ x trivial).hom (Py.appTop f)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ExistsFiniteSetOfNonZeroDivisors : Prop :=
  ∀ (V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (Xv Xy : Scheme.{u}) (P : Xv ⟶ V.X) (Py : Xy ⟶ Y.X) (a : Y.X ⟶ V.X)
    (ma : Xy ⟶ Xv), IsProper P → IsPullback ma Py P a → ∀ (J1 J2 : Xy.IdealSheafData),
    ∃ W : Set Y.X, W.Finite ∧ ∀ f : Γ(Y.X, ⊤), (∀ w ∈ W, w ∈ Y.X.basicOpen f) →
      ∀ (x : Xy) (r : Xy.presheaf.stalk x),
        (Xy.presheaf.germ ⊤ x trivial).hom (Py.appTop f) * r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J1 x ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J2 x →
        r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J1 x ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.stalkIdeal J2 x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.StalkIdealConditions
