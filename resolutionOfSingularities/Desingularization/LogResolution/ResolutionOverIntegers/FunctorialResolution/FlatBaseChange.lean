import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Mathlib.AlgebraicGeometry.Fiber
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

def BlowupReducedAndDense : Prop :=
  ∀ (X Z : Scheme.{u}) (π : Z ⟶ X) (I : X.IdealSheafData), IsBlowupAlong π I → IsReduced X →
    IsReduced Z ∧ Dense (π ⁻¹' (I.support : Set X)ᶜ)

def RegularIffOfFlatRegularClosedFiber : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B],
    IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) →
    (IsRegularLocalRing A ↔ IsRegularLocalRing B)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution
