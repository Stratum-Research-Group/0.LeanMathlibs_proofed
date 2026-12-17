import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.HironakaResolution.Blowup.BlowupExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup

noncomputable abbrev kernelOfPowMul {X W₁ : Scheme.{u}} (π₁ : W₁ ⟶ X) (I : X.IdealSheafData) (J : W₁.IdealSheafData)
    (d : ℕ) : X.IdealSheafData :=
  Scheme.Hom.ker (((I.comap π₁) ^ d * J).subschemeι ≫ π₁)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup
