import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescentConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescentAt (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) : Prop :=
  ∀ (X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X) (ξ : X.X) (hb : b.f y = ξ), R.IsGenericSingular Y y → R.IsGenericSingular X ξ →
    ∀ I : (R.localScheme Y y).IdealSheafData, R.HasRegularBlowupOverClosedPoint Y y I →
    (∀ (Z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (z : Z.X), R.IsGenericSingular Z z → ∀ (c d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z Y) (hc : c.f z = y) (hd : d.f z = y),
      c.f ≫ b.f = d.f ≫ b.f → I.comap (R.localSchemeMapOfEq c z y hc) = I.comap (R.localSchemeMapOfEq d z y hd)) →
    I.comap (pullback.fst (R.localSchemeMapOfEq b y ξ hb) (R.localSchemeMapOfEq b y ξ hb)) =
      I.comap (pullback.snd (R.localSchemeMapOfEq b y ξ hb) (R.localSchemeMapOfEq b y ξ hb))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescent : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescentAt R

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberSquareDescentConditions
