import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeBlowups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeOfBlowupsIsBlowup : Prop :=
  ∀ (X W₁ W₂ : Scheme.{u}) [IsNoetherian X] (π₁ : W₁ ⟶ X) (π₂ : W₂ ⟶ W₁) (I : X.IdealSheafData)
    (J : W₁.IdealSheafData), IsReduced X → IsNowhereDense (I.support : Set X) → IsNowhereDense (J.support : Set W₁) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₁ I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₂ J → ∃ d₀ : ℕ, ∀ d ≥ d₀,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (π₂ ≫ π₁) (Scheme.Hom.ker (((I.comap π₁) ^ d * J).subschemeι ≫ π₁))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllLocallyCanonicalCharZeroOfBlowups : Prop := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsLocallyCanonicalOfNormalizedBlowup.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeOfBlowupsIsBlowup.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllLocallyCanonicalCharZero.{u}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeBlowups
