import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.CoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SliceConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SmoothPullbacksAgreeWithCoordinates (n : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (Xv Xy : Scheme.{u}) (P : Xv ⟶ V.X) (Py : Xy ⟶ Y.X)
    (a b : Y.X ⟶ V.X) (ma mb : Xy ⟶ Xv), IsProper P → Smooth a → Smooth b →
    IsPullback ma Py P a → IsPullback mb Py P b →
    ∀ (β : ULift.{u} (Fin n) → Γ(Y.X, ⊤)),
      Etale (AffineSpace.homOfVector a β) → Etale (AffineSpace.homOfVector b β) →
    ∀ (K : Xv.IdealSheafData) (ξ : V.X), CharP (V.X.residueField ξ) p →
    (K.support : Set Xv) ⊆ P ⁻¹' closure {ξ} →
    ∀ y : Y.X, a y = ξ → b y = ξ →
    (∀ z : Y.X, a z = ξ → z ⤳ y → z = y) → (∀ z : Y.X, b z = ξ → z ⤳ y → z = y) →
    (∀ (Y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ι : Y'.X ⟶ Y.X), Etale (ι ≫ a) → Etale (ι ≫ b) → ∀ y' : Y'.X,
      a (ι y') = ξ → b (ι y') = ξ → (∀ z : Y'.X, a (ι z) = ξ → z ⤳ y' → z = y') →
      (K.comap ma).comap (pullback.fst Py (Y'.X.fromSpecStalk y' ≫ ι)) =
        (K.comap mb).comap (pullback.fst Py (Y'.X.fromSpecStalk y' ≫ ι))) →
    (K.comap ma).comap (pullback.fst Py (Y.X.fromSpecStalk y)) =
      (K.comap mb).comap (pullback.fst Py (Y.X.fromSpecStalk y))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.IdealEqualityLiftsFromSlices : Prop :=
  ∀ (V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (Xv Xy : Scheme.{u}) (P : Xv ⟶ V.X) (Py : Xy ⟶ Y.X) (a : Y.X ⟶ V.X)
    (ma : Xy ⟶ Xv), IsProper P → IsPullback ma Py P a → ∀ (J1 J2 : Xy.IdealSheafData),
    ∃ W : Set Y.X, W.Finite ∧ ∀ (f : Γ(Y.X, ⊤)) (Y' : Scheme.{u}) (ι : Y' ⟶ Y.X) (y' : Y'),
      (∀ w ∈ W, w ∈ Y.X.basicOpen f) → Function.Surjective (ι.stalkMap y').hom →
      RingHom.ker (ι.stalkMap y').hom = Ideal.span {(Y.X.presheaf.germ ⊤ (ι y') trivial).hom f} →
      J1.comap (pullback.fst Py (Y'.fromSpecStalk y' ≫ ι)) =
        J2.comap (pullback.fst Py (Y'.fromSpecStalk y' ≫ ι)) →
      J1.comap (pullback.fst Py (Y.X.fromSpecStalk (ι y'))) =
        J2.comap (pullback.fst Py (Y.X.fromSpecStalk (ι y')))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.ExistsCoordinateReducingSlice : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a b : Y.X ⟶ V.X), Smooth a → Smooth b →
    ∀ (m : ℕ) (β : ULift.{u} (Fin (m + 1)) → Γ(Y.X, ⊤)),
      Etale (AffineSpace.homOfVector a β) → Etale (AffineSpace.homOfVector b β) →
    ∀ (ξ : V.X), CharP (V.X.residueField ξ) p → ∀ y : Y.X, a y = ξ → b y = ξ →
    (∀ z : Y.X, a z = ξ → z ⤳ y → z = y) → (∀ z : Y.X, b z = ξ → z ⤳ y → z = y) →
    ∀ W : Set Y.X, W.Finite →
    ∃ (f : Γ(Y.X, ⊤)) (Y1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ι : Y1.X ⟶ Y.X) (β1 : ULift.{u} (Fin m) → Γ(Y1.X, ⊤)) (y1 : Y1.X),
      Smooth (ι ≫ a) ∧ Smooth (ι ≫ b) ∧
      Etale (AffineSpace.homOfVector (ι ≫ a) β1) ∧ Etale (AffineSpace.homOfVector (ι ≫ b) β1) ∧
      a (ι y1) = ξ ∧ b (ι y1) = ξ ∧
      (∀ z : Y1.X, a (ι z) = ξ → z ⤳ y1 → z = y1) ∧ (∀ z : Y1.X, b (ι z) = ξ → z ⤳ y1 → z = y1) ∧
      y ⤳ ι y1 ∧ (∀ w ∈ W, w ∈ Y.X.basicOpen f) ∧
      Function.Surjective (ι.stalkMap y1).hom ∧
      RingHom.ker (ι.stalkMap y1).hom = Ideal.span {(Y.X.presheaf.germ ⊤ (ι y1) trivial).hom f}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal.SliceConditions
