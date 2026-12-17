import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Etale
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightConditions
open AlgebraicGeometry CategoryTheory Polynomial Order

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.EtalePreservesCoheight : Prop :=
  ∀ (X S : Scheme.{u}) (f : X ⟶ S), Etale f → ∀ x : X, coheight (f x) = coheight x

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightIncreasesOnHypersurface : Prop :=
  ∀ (S : Scheme.{u}) (n : Type u) (i : n) (g : ℤ[X]), g.Monic → ∀ w : AffineSpace n S,
    w ∉ (AffineSpace n S).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord S i) g) →
    coheight ((AffineSpace n S ↘ S) w) + 1 ≤ coheight w

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightBoundOnMaximalHypersurfacePoints : Prop :=
  ∀ (S : Scheme.{u}) [IsLocallyNoetherian S] (n : Type u) [Finite n] (i : n) (g : ℤ[X]), g.Monic →
    ∀ w : AffineSpace n S,
    w ∉ (AffineSpace n S).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord S i) g) →
    (∀ w' : AffineSpace n S, (AffineSpace n S ↘ S) w' = (AffineSpace n S ↘ S) w →
      w' ∉ (AffineSpace n S).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord S i) g) → w' ⤳ w → w' = w) →
    coheight w ≤ coheight ((AffineSpace n S ↘ S) w) + 1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightConditions
