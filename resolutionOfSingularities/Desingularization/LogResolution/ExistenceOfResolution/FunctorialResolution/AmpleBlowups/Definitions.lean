import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.Definitions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.ProperBirationalAmpleIsBlowup : Prop :=
  ∀ (X Y : Scheme.{u}) [IsNoetherian X] (φ : Y ⟶ X) [IsProper φ] (L : Y.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X → IsReduced Y →
    (∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (φ ∣_ U) ∧ Dense ((φ ⁻¹ᵁ U : Y.Opens) : Set Y)) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple φ L → ∃ n : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong φ ((L ^ n).map φ)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.Definitions
