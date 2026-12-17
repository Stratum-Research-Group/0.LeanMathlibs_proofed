import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.AgreementCondition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.SmoothPullbacksAgree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (Xv Xy : Scheme.{u}) (P : Xv ⟶ V.X) (Py : Xy ⟶ Y.X)
    (a b : Y.X ⟶ V.X) (ma mb : Xy ⟶ Xv), IsProper P → Smooth a → Smooth b →
    IsPullback ma Py P a → IsPullback mb Py P b →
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

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.AgreementCondition
